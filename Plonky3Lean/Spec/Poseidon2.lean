module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Defs
public import P3Field

@[expose] public section

/-!
# Poseidon2: the permutation, and BabyBear's internal matrices

The Poseidon2 permutation of Grassi, Khovratovich and Schofnegger, "Poseidon2: A Faster Version of
the Poseidon Hash Function" (AFRICACRYPT 2023, ePrint 2023/323), Section 5 and Algorithm 1, for a
state whose width is a multiple of four.

* **The permutation.** `permute` is the paper's round structure: the external matrix; `R_F / 2`
  external rounds; `R_P` internal rounds; `R_F / 2` external rounds.
  An external round adds a round constant to every element, applies the S-box `x ↦ x^d` to every
  element, and multiplies by the external matrix `M_E`.
  An internal round adds a round constant to the first element, applies the S-box to it, and
  multiplies by the internal matrix `M_I`.

* **The matrices.** `M_E` is `circ(2·M4, M4, …, M4)` for a 4×4 matrix `M4`: `M4` on each block of
  four, then the sum of the blocks added to each block (`externalLinear`).
  `M_I` has ones off the diagonal: it is `J + Diag(V)`, with `J` the all-ones matrix
  (`internalLinear`).
  The paper leaves `M4` and `V` to the instance, subject to conditions this file does not state.

* **The parameters** are arguments: the width, `d`, `M4`, `V` and the round constants (`Params`).

* **BabyBear's `V`.** `babyBearDiag16`, `babyBearDiag24` and `babyBearDiag32` are the vectors
  Plonky3 uses for BabyBear at widths 16, 24 and 32. They are copied from the comments in
  `baby-bear/src/poseidon2.rs`, which is also where the code that implements them is; there is no
  second source for them.

Only `internalLinear`, through `internalLinearTail`, is connected to extracted code so far
(`Plonky3Lean/Claims/BabyBear/Poseidon2.lean`). No claim is stated against `permute`,
`externalLinear` or the rounds: the code that would have to compute them does not extract
(`docs/extractor-issues.md` 9, 11 and 32).

`Models` is what a claim about code generic over `R: PrimeCharacteristicRing` assumes of the
trait dictionary it is given.
-/

open Aeneas Aeneas.Std CoreModels

namespace Plonky3Lean.Spec.Poseidon2

variable {F : Type}

/-! ## The linear layers -/

section Ring

variable [CommRing F]

/-- `M4 · x` for the block of four that starts at index `4b` of `s`: entry `k` of the product.
Indices past the end of `s` read as zero. -/
def blockM4 (m4 : Fin 4 → Fin 4 → F) (s : List F) (b : ℕ) (k : Fin 4) : F :=
  ((List.finRange 4).map fun j => m4 k j * s.getD (4 * b + j.val) 0).sum

/-- The external matrix `M_E = circ(2·M4, M4, …, M4)`, applied to a state whose length is a
multiple of four: `M4` on each block of four, then the sum of all the blocks added to each. -/
def externalLinear (m4 : Fin 4 → Fin 4 → F) (s : List F) : List F :=
  (List.finRange s.length).map fun i =>
    let k : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    blockM4 m4 s (i.val / 4) k + ((List.range (s.length / 4)).map fun b => blockM4 m4 s b k).sum

/-- The internal matrix `M_I = J + Diag(V)`, applied to a state: entry `i` is the sum of the state
plus `V[i]` times entry `i`. -/
def internalLinear (V s : List F) : List F :=
  List.zipWith (fun x v => s.sum + v * x) s V

/-- Entries `1..` of `(J + Diag(V)) · s`, given the sum of `s`; entry `0` is left as it is.

This is the part of the internal matrix Plonky3's `internal_layer_mat_mul` computes: its caller
sets entry `0` and passes the sum. -/
def internalLinearTail (V : List F) (sum : F) (s : List F) : List F :=
  match s, V with
  | x :: xs, _ :: vs => x :: List.zipWith (fun y v => sum + v * y) xs vs
  | s, _ => s

/-- `(J + Diag(V)) · s` is `internalLinearTail` once entry `0` holds `sum + V[0] · s[0]`. -/
theorem internalLinear_cons (v : F) (vs : List F) (x : F) (xs : List F) :
    internalLinear (v :: vs) (x :: xs) =
      internalLinearTail (v :: vs) (x :: xs).sum (((x :: xs).sum + v * x) :: xs) := rfl

/-! ## The rounds and the permutation -/

/-- The parameters of a Poseidon2 instance. -/
structure Params (F : Type) where
  /-- The S-box exponent `d`. -/
  d : ℕ
  /-- The 4×4 matrix `M4` of the external layer. -/
  m4 : Fin 4 → Fin 4 → F
  /-- The vector `V` of the internal matrix `J + Diag(V)`. -/
  diag : List F
  /-- The round constants of the first `R_F / 2` external rounds, one vector per round. -/
  initial : List (List F)
  /-- The round constants of the internal rounds, one element per round. -/
  internal : List F
  /-- The round constants of the last `R_F / 2` external rounds, one vector per round. -/
  terminal : List (List F)

/-- One external round: add the round constants, apply the S-box to every element, multiply by
`M_E`. -/
def externalRound (P : Params F) (rc s : List F) : List F :=
  externalLinear P.m4 ((List.zipWith (· + ·) s rc).map (· ^ P.d))

/-- One internal round: add the round constant to the first element, apply the S-box to it,
multiply by `M_I`. -/
def internalRound (P : Params F) (c : F) (s : List F) : List F :=
  match s with
  | [] => []
  | x :: xs => internalLinear P.diag ((x + c) ^ P.d :: xs)

/-- The Poseidon2 permutation (the paper's Algorithm 1). -/
def permute (P : Params F) (s : List F) : List F :=
  let s := externalLinear P.m4 s
  let s := P.initial.foldl (fun s rc => externalRound P rc s) s
  let s := P.internal.foldl (fun s c => internalRound P c s) s
  P.terminal.foldl (fun s rc => externalRound P rc s) s

end Ring

/-! ## BabyBear's internal matrices -/

section Field

variable (F) [Field F]

/-- `V` for BabyBear at width 16, as `baby-bear/src/poseidon2.rs` states it. -/
def babyBearDiag16 : List F :=
  [-2, 1, 2, 1 / 2, 3, 4, -(1 / 2), -3, -4, 1 / 2 ^ 8, 1 / 2 ^ 2, 1 / 2 ^ 3, 1 / 2 ^ 27,
    -(1 / 2 ^ 8), -(1 / 2 ^ 4), -(1 / 2 ^ 27)]

/-- `V` for BabyBear at width 24, as `baby-bear/src/poseidon2.rs` states it. -/
def babyBearDiag24 : List F :=
  [-2, 1, 2, 1 / 2, 3, 4, -(1 / 2), -3, -4, 1 / 2 ^ 8, 1 / 2 ^ 2, 1 / 2 ^ 3, 1 / 2 ^ 4,
    1 / 2 ^ 7, 1 / 2 ^ 9, 1 / 2 ^ 27, -(1 / 2 ^ 8), -(1 / 2 ^ 2), -(1 / 2 ^ 3), -(1 / 2 ^ 4),
    -(1 / 2 ^ 5), -(1 / 2 ^ 6), -(1 / 2 ^ 7), -(1 / 2 ^ 27)]

/-- `V` for BabyBear at width 32, as `baby-bear/src/poseidon2.rs` states it. -/
def babyBearDiag32 : List F :=
  [-2, 1, 2, 1 / 2, 3, 4, -(1 / 2), -3, -4, 1 / 2 ^ 8, 1 / 2 ^ 2, 1 / 2 ^ 3, 1 / 2 ^ 4,
    1 / 2 ^ 5, 1 / 2 ^ 6, 1 / 2 ^ 7, 1 / 2 ^ 9, 1 / 2 ^ 10, 1 / 2 ^ 12, 1 / 2 ^ 27,
    -(1 / 2 ^ 8), -(1 / 2 ^ 2), -(1 / 2 ^ 3), -(1 / 2 ^ 4), -(1 / 2 ^ 5), -(1 / 2 ^ 6),
    -(1 / 2 ^ 7), -(1 / 2 ^ 9), -(1 / 2 ^ 10), -(1 / 2 ^ 12), -(1 / 2 ^ 14), -(1 / 2 ^ 27)]

end Field

/-! ## What generic code assumes of its ring -/

/-- A `PrimeCharacteristicRing` dictionary computes in the field `F`.

`toF` reads an element of `R` as an element of `F`, and `good` is the invariant the operations need
and keep (for a Montgomery field, that the stored value is reduced).
Each member a claim uses is the field operation on elements that satisfy `good`, and its result
satisfies `good`.

The model has no such dictionary for `MontyField31` (`docs/extractor-issues.md` 9), so a claim
with this hypothesis says what the generic code does with a correct ring, and nothing about a
particular field's operations. -/
structure Models {R : Type} (inst : p3_field.field.PrimeCharacteristicRing R) [Field F]
    (toF : R → F) (good : Set R) : Prop where
  dup : ∀ a, a ∈ good → inst.dupDupInst.dup a ⦃ c => c ∈ good ∧ toF c = toF a ⦄
  add : ∀ a b, a ∈ good → b ∈ good →
    inst.coreopsarithAddInst.add a b ⦃ c => c ∈ good ∧ toF c = toF a + toF b ⦄
  sub : ∀ a b, a ∈ good → b ∈ good →
    inst.coreopsarithSubInst.sub a b ⦃ c => c ∈ good ∧ toF c = toF a - toF b ⦄
  add_assign : ∀ a b, a ∈ good → b ∈ good →
    inst.coreopsarithAddAssignInst.add_assign a b ⦃ c => c ∈ good ∧ toF c = toF a + toF b ⦄
  double : ∀ a, a ∈ good → inst.double a ⦃ c => c ∈ good ∧ toF c = 2 * toF a ⦄
  halve : ∀ a, a ∈ good → inst.halve a ⦃ c => c ∈ good ∧ toF c = toF a / 2 ⦄
  div_2exp_u64 : ∀ a (n : Std.U64), a ∈ good →
    inst.div_2exp_u64 a n ⦃ c => c ∈ good ∧ toF c = toF a / 2 ^ n.val ⦄

end Plonky3Lean.Spec.Poseidon2
