module

public import CompPoly.Fields.BabyBear
public import Plonky3Lean.Proofs.Field.BabyBear
public import Plonky3Lean.Proofs.Field.BabyBear.Arith
public import Plonky3Lean.Proofs.Field.BabyBear.Constants
public import Plonky3Lean.Proofs.Field.BabyBear.DotSum
public import Plonky3Lean.Proofs.Field.BabyBear.Element
public import Plonky3Lean.Proofs.Field.BabyBear.Extension
public import Plonky3Lean.Proofs.Field.BabyBear.Generic
public import ToCompPoly.Fields.BabyBear.ExtTwoAdic

@[expose] public section

/-!
# BabyBear: claims

What this repository asserts about p3-baby-bear, at the Plonky3 commit pinned
in `plonky3/`. The model is the extraction in `crates/baby-bear` and the scoped
extraction in `crates/monty-31`; `PRIME`, `MontyParams` and the other names are
`Plonky3Lean.Spec.BabyBear`'s aliases for its constants, and `BabyBear.*` is
CompPoly's specification of the field, extended by `ToCompPoly` with what is
staged for CompPoly but not yet upstream (the binomial extensions, the
multiplicative generator).

Not claimed: the scalar arithmetic that does not go through the claimed
operators, inversion, `sum_array` and `dot_product`, which is exponentiation,
the other `PrimeCharacteristicRing` methods BabyBear overrides (`mul_2exp_u64`
and `div_2exp_u64` with their `MONTY_POWERS_OF_TWO` table), `Sum::sum`, the
integer conversions (`QuotientMap`'s `from_int` and its variants) and
deserialization; the packed (SIMD) arithmetic, except AVX2's, NEON's and
AVX-512's (`Claims/BabyBear/Avx2.lean`, `Neon.lean` and `Avx512.lean`), and the
extension-field arithmetic; the extension fields' `EXT_GENERATOR`s; the
Poseidon1 and Poseidon2 permutations or the MDS layer (Poseidon2's internal
matrices are in `Claims/BabyBear/Poseidon2.lean`); and the values of the round
constants. Poseidon and the DFTs call `dot_product` and `sum_array`
through generic code that is not extracted, so the claims about the two
methods say nothing about those callers.

The claims about `sum_array` for `N >= 8` and `dot_product` for `N >= 9` are
about the bodies that pre-patches `monty-31/050` and `monty-31/060` give those
arms (an index loop in place of iterator adapters); that the patched arms
compute what the unpatched ones do is tested, not proved (`TRUST.md`).
-/

open Aeneas Aeneas.Std CoreModels
open p3_baby_bear
open Plonky3Lean.Spec.BabyBear

namespace Plonky3Lean.Claims.P3BabyBear

/-! ## `BabyBearParameters`: the trait instances return these constants

aeneas turns each associated constant of a trait impl into a field of the
generated instance, of type `RustM _`. These four claims say that reading a
constant through the instance, as generic code such as `MontyField31::new`
does, returns the named constant without failing. The claims below about
`PRIME`, `MONTY_MU`, `MONTY_BITS` and `TWO_ADICITY` therefore apply to the
values that generic code sees. -/

/-- Reading `<BabyBearParameters as MontyParameters>::PRIME` through the
generated `MontyParameters` instance returns `PRIME`, without failing. -/
theorem baby_bear.BabyBearParameters.PRIME.from_instance :
    MontyParams.PRIME = .ok PRIME :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.PRIME.from_instance

/-- Reading `<BabyBearParameters as MontyParameters>::MONTY_MU` through the
generated `MontyParameters` instance returns `MONTY_MU`, without failing. -/
theorem baby_bear.BabyBearParameters.MONTY_MU.from_instance :
    MontyParams.MONTY_MU = .ok MONTY_MU :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.MONTY_MU.from_instance

/-- Reading `<BabyBearParameters as MontyParameters>::MONTY_BITS` through the
generated `MontyParameters` instance returns `MONTY_BITS`, without failing. -/
theorem baby_bear.BabyBearParameters.MONTY_BITS.from_instance :
    MontyParams.MONTY_BITS = .ok MONTY_BITS :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.MONTY_BITS.from_instance

/-- Reading `TWO_ADICITY` through the generated `TwoAdicData` instance of
`BabyBearParameters` returns `TWO_ADICITY`, without failing. -/
theorem baby_bear.BabyBearParameters.TWO_ADICITY.from_instance :
    TwoAdicParams.TWO_ADICITY = .ok TWO_ADICITY :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.TWO_ADICITY.from_instance

/-! ## `BabyBearParameters`: the constants against the specification

Each claim reads a constant as a natural number (`.val` of the `u32` or
`usize`) and compares it with CompPoly's independent specification of the
BabyBear field, or with a number-theoretic property the Rust relies on. -/

/-- The modulus `PRIME` (`0x78000001` in `baby-bear/src/baby_bear.rs`) is
CompPoly's `BabyBear.fieldSize`, `2^31 - 2^27 + 1 = 2013265921`: the extracted
field and the specified one have the same order. -/
theorem baby_bear.BabyBearParameters.PRIME.eq_fieldSize :
    PRIME.val = BabyBear.fieldSize :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.PRIME.eq_fieldSize

/-- The modulus `PRIME` is a prime number, so the integers modulo it form a
field. The proof uses CompPoly's Pratt certificate for `BabyBear.fieldSize`. -/
theorem baby_bear.BabyBearParameters.PRIME.is_prime :
    Nat.Prime PRIME.val :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.PRIME.is_prime

/-- `gcd(7, p - 1) = 1` for the modulus `p = PRIME`. This is the fact behind
BabyBear's `RelativelyPrimePower<7>` impl, which Poseidon's S-box relies on:
it makes `x ↦ x^7` a permutation of the field. (`3` does not work for
BabyBear, since `p - 1 = 2^27 · 3 · 5`.) -/
theorem baby_bear.BabyBearParameters.PRIME.coprime_seven_pred :
    Nat.Coprime 7 (PRIME.val - 1) :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.PRIME.coprime_seven_pred

/-- `MONTY_BITS` is `32`: Montgomery form uses the radix `R = 2^32`, which is
what `MontyField31::new` asserts. Both sides come from the extraction, so this
checks that the constant was extracted correctly, not anything about the
field. -/
theorem baby_bear.BabyBearParameters.MONTY_BITS.val_eq_32 :
    MONTY_BITS.val = 32 :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.MONTY_BITS.val_eq_32

/-- `MONTY_MU` (`0x88000001`) is the inverse of `PRIME` modulo `2^32`:
`PRIME · MONTY_MU ≡ 1 (mod 2^32)`. This is the precondition of Montgomery
reduction, and one of the four assertions in `MontyField31::new`. -/
theorem baby_bear.BabyBearParameters.MONTY_MU.inverse :
    (PRIME.val * MONTY_MU.val) % (2 ^ 32) = 1 :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.MONTY_MU.inverse

/-- `TWO_ADICITY` is CompPoly's `BabyBear.twoAdicity`, `27`: the extracted and
the specified two-adicity agree. -/
theorem baby_bear.BabyBearParameters.TWO_ADICITY.eq_twoAdicity :
    TWO_ADICITY.val = BabyBear.twoAdicity :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.TWO_ADICITY.eq_twoAdicity

/-- `p - 1 = 2^TWO_ADICITY · 15` for the modulus `p = PRIME`. So the field's
multiplicative group has a subgroup of order `2^TWO_ADICITY`, which is the
largest two-adic FFT domain. The odd part `15` is fixed in the statement, so
this on its own does not say that `TWO_ADICITY` is the largest such exponent;
`TWO_ADICITY.maximal` does. -/
theorem baby_bear.BabyBearParameters.TWO_ADICITY.factorization :
    PRIME.val - 1 = 2 ^ TWO_ADICITY.val * 15 :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.TWO_ADICITY.factorization

/-- `2^(TWO_ADICITY + 1)` does not divide `p - 1`, so `2^TWO_ADICITY` is the
largest power of two that divides `p - 1`: `TWO_ADICITY` is exactly the field's
two-adicity, not merely a lower bound for it. -/
theorem baby_bear.BabyBearParameters.TWO_ADICITY.maximal :
    ¬ 2 ^ (TWO_ADICITY.val + 1) ∣ PRIME.val - 1 :=
  Proofs.P3BabyBear.baby_bear.BabyBearParameters.TWO_ADICITY.maximal

/-! ## The `BabyBear` constructors

`BabyBear` is `MontyField31<BabyBearParameters>`, and its constructors are
`MontyField31`'s at `BabyBearParameters` (`MontyParams`). In Aeneas,
`m ⦃ r => P r ⦄` states that `m` returns a value `r` (it does not panic) and
that `P r` holds. -/

/-- For every `u32` input `x`, `BabyBear::new x` does not panic, and the field
element it returns stores `x · 2^32 mod p` (with `p = BabyBear.fieldSize`):
`x` in Montgomery form, reduced into `[0, p)`. This covers inputs `x ≥ p` too.
`MontyField31::new` first checks four facts about the parameters: `PRIME` is
odd, `PRIME < 2^31`, `MONTY_BITS = 32`, and
`PRIME · MONTY_MU ≡ 1 (mod 2^32)`. In Rust they are compile-time assertions;
Aeneas keeps them as runtime checks, so this claim includes that all four pass
for BabyBear. -/
theorem baby_bear.BabyBear.new.montgomery_form (x : Std.U32) :
    p3_monty_31.monty_31.MontyField31.new MontyParams x
      ⦃ r => r.value.val = x.val * 2 ^ 32 % BabyBear.fieldSize ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new.montgomery_form x

/-- For every array of `N` `u32`s, `BabyBear::new_array` does not panic: it
returns an array of `N` field elements. It says nothing about the values. -/
theorem baby_bear.BabyBear.new_array.never_panics {N : Std.Usize} (input : Array Std.U32 N) :
    ∃ r, p3_monty_31.monty_31.MontyField31.new_array MontyParams input = .ok r :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new_array.never_panics input

/-- For every `M × N` array of `u32`s, `BabyBear::new_2d_array` does not panic:
it returns an `M × N` array of field elements. It says nothing about the
values. -/
theorem baby_bear.BabyBear.new_2d_array.never_panics {N M : Std.Usize}
    (input : Array (Array Std.U32 N) M) :
    ∃ r, p3_monty_31.monty_31.MontyField31.new_2d_array MontyParams input = .ok r :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new_2d_array.never_panics input

/-! ## The constructors, as field elements

`Plonky3Lean.Spec.BabyBear.toField` reads a stored value as the field element it
stands for, in CompPoly's `BabyBear.Field` (`ZMod p`), and `Canonical` says the
stored value is fully reduced. Every constant in `baby-bear/src/baby_bear.rs`
is built by one of these three constructors from literal `u32`s, so these
claims are what the constant claims below rest on. -/

/-- For every `u32` input `x`, `BabyBear::new x` returns the field element
`x mod p`, stored canonically (`< p`). This is `new.montgomery_form` read
through `toField`: the stored `x · 2^32 mod p` decodes to `x`. -/
theorem baby_bear.BabyBear.new.toField (x : Std.U32) :
    p3_monty_31.monty_31.MontyField31.new MontyParams x
      ⦃ r => Canonical r ∧ toField r = (x.val : BabyBear.Field) ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new.toField x

/-- `BabyBear::new_array` returns, for each input `x`, the field element
`x mod p`, in order and stored canonically. -/
theorem baby_bear.BabyBear.new_array.toField {N : Std.Usize} (input : Array Std.U32 N) :
    p3_monty_31.monty_31.MontyField31.new_array MontyParams input
      ⦃ r => (∀ y ∈ r.val, Canonical y) ∧
        r.val.map Spec.BabyBear.toField = input.val.map (fun x => (x.val : BabyBear.Field)) ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new_array.toField input

/-- `BabyBear::new_2d_array` returns, for each input `x`, the field element
`x mod p`, row by row and stored canonically. -/
theorem baby_bear.BabyBear.new_2d_array.toField {N M : Std.Usize}
    (input : Array (Array Std.U32 N) M) :
    p3_monty_31.monty_31.MontyField31.new_2d_array MontyParams input
      ⦃ r => (∀ row ∈ r.val, ∀ y ∈ row.val, Canonical y) ∧
        r.val.map (fun row => row.val.map Spec.BabyBear.toField) =
          input.val.map (fun row => row.val.map (fun x => (x.val : BabyBear.Field))) ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.new_2d_array.toField input

/-! ## `FieldParameters`: the named field elements

`MONTY_ZERO`, `MONTY_ONE`, `MONTY_TWO`, `MONTY_NEG_ONE` and `HALF_P_PLUS_1` are
p3-monty-31's defaults, which BabyBear inherits; `MONTY_GEN` is BabyBear's own.
Each is a `RustM` value, read through the `FieldParameters` instance as generic
code sees it. -/

/-- `MONTY_ZERO` is the field element `0`, stored canonically. -/
theorem baby_bear.BabyBearParameters.MONTY_ZERO.toField :
    FieldParams.MONTY_ZERO ⦃ r => Canonical r ∧ Spec.BabyBear.toField r = 0 ⦄ :=
  Proofs.P3BabyBear.FieldParams.MONTY_ZERO.toField

/-- `MONTY_ONE` is the field element `1`, stored canonically. -/
theorem baby_bear.BabyBearParameters.MONTY_ONE.toField :
    FieldParams.MONTY_ONE ⦃ r => Canonical r ∧ Spec.BabyBear.toField r = 1 ⦄ :=
  Proofs.P3BabyBear.FieldParams.MONTY_ONE.toField

/-- `MONTY_TWO` is the field element `2`, stored canonically. -/
theorem baby_bear.BabyBearParameters.MONTY_TWO.toField :
    FieldParams.MONTY_TWO ⦃ r => Canonical r ∧ Spec.BabyBear.toField r = 2 ⦄ :=
  Proofs.P3BabyBear.FieldParams.MONTY_TWO.toField

/-- `MONTY_NEG_ONE`, built as `new(PRIME - 1)`, is the field element `-1`,
stored canonically; computing `PRIME - 1` does not underflow. -/
theorem baby_bear.BabyBearParameters.MONTY_NEG_ONE.toField :
    FieldParams.MONTY_NEG_ONE ⦃ r => Canonical r ∧ Spec.BabyBear.toField r = -1 ⦄ :=
  Proofs.P3BabyBear.FieldParams.MONTY_NEG_ONE.toField

/-- `HALF_P_PLUS_1` is the plain integer `(p + 1) / 2`, not a Montgomery form,
computed without overflow. As an integer modulo `p` it is the inverse of `2`,
which is what halving relies on. -/
theorem baby_bear.BabyBearParameters.HALF_P_PLUS_1.spec :
    FieldParams.HALF_P_PLUS_1 ⦃ h => h.val = (BabyBear.fieldSize + 1) / 2 ∧
      (h.val : BabyBear.Field) * 2 = 1 ⦄ :=
  Proofs.P3BabyBear.FieldParams.HALF_P_PLUS_1.spec

/-- `MONTY_GEN` (`BabyBear::new(31)`) generates the multiplicative group of the
field: it is stored canonically, and its order is `p - 1`. -/
theorem baby_bear.BabyBearParameters.MONTY_GEN.generator :
    FieldParams.MONTY_GEN ⦃ g => Canonical g ∧
      orderOf (Spec.BabyBear.toField g) = BabyBear.fieldSize - 1 ⦄ :=
  Proofs.P3BabyBear.FieldParams.MONTY_GEN.generator

/-! ## `TwoAdicData`: the roots of unity

The trait requires the `i`-th entry of `TWO_ADIC_GENERATORS` to be a `2^i`-th
root of unity whose square is the `(i - 1)`-th entry, `ROOTS_8` and `ROOTS_16`
to agree with it, and the `INV_` tables to hold the inverses. The table is
compared with CompPoly's independently stated `BabyBear.twoAdicGenerators`. -/

/-- `TWO_ADIC_GENERATORS` is, entry for entry, CompPoly's table of BabyBear
two-adic generators, and every entry is stored canonically. -/
theorem baby_bear.BabyBearParameters.TWO_ADIC_GENERATORS.eq_twoAdicGenerators :
    TwoAdicParams.TWO_ADIC_GENERATORS ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Spec.BabyBear.toField = BabyBear.twoAdicGenerators ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.TWO_ADIC_GENERATORS.eq_twoAdicGenerators

/-- `TWO_ADIC_GENERATORS` has `TWO_ADICITY + 1 = 28` entries, and entry `i` has
order exactly `2^i`: it is a primitive `2^i`-th root of unity. -/
theorem baby_bear.BabyBearParameters.TWO_ADIC_GENERATORS.order :
    TwoAdicParams.TWO_ADIC_GENERATORS ⦃ s => s.val.length = TWO_ADICITY.val + 1 ∧
      ∀ i (h : i < s.val.length), orderOf (Spec.BabyBear.toField s.val[i]) = 2 ^ i ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.TWO_ADIC_GENERATORS.order

/-- Each entry of `TWO_ADIC_GENERATORS` squares to the one before it. -/
theorem baby_bear.BabyBearParameters.TWO_ADIC_GENERATORS.sq_succ :
    TwoAdicParams.TWO_ADIC_GENERATORS ⦃ s => ∀ i (h : i + 1 < s.val.length),
      Spec.BabyBear.toField s.val[i + 1] ^ 2 = Spec.BabyBear.toField s.val[i] ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.TWO_ADIC_GENERATORS.sq_succ

/-- `ROOTS_8` is `[1, ω, ω², ω³]` for `ω = TWO_ADIC_GENERATORS[3]`, the
primitive 8th root of unity, stored canonically. -/
theorem baby_bear.BabyBearParameters.ROOTS_8.eq :
    TwoAdicParams.ROOTS_8 ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Spec.BabyBear.toField =
        (List.range 4).map (fun j => BabyBear.twoAdicGenerators[3]! ^ j) ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.ROOTS_8.eq

/-- `INV_ROOTS_8` holds the inverses of `ROOTS_8`, in the same order, stored
canonically. -/
theorem baby_bear.BabyBearParameters.INV_ROOTS_8.eq :
    TwoAdicParams.INV_ROOTS_8 ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Spec.BabyBear.toField =
        (List.range 4).map (fun j => (BabyBear.twoAdicGenerators[3]! ^ j)⁻¹) ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.INV_ROOTS_8.eq

/-- `ROOTS_16` is `[1, ω, …, ω⁷]` for `ω = TWO_ADIC_GENERATORS[4]`, the
primitive 16th root of unity, stored canonically. -/
theorem baby_bear.BabyBearParameters.ROOTS_16.eq :
    TwoAdicParams.ROOTS_16 ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Spec.BabyBear.toField =
        (List.range 8).map (fun j => BabyBear.twoAdicGenerators[4]! ^ j) ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.ROOTS_16.eq

/-- `INV_ROOTS_16` holds the inverses of `ROOTS_16`, in the same order, stored
canonically. -/
theorem baby_bear.BabyBearParameters.INV_ROOTS_16.eq :
    TwoAdicParams.INV_ROOTS_16 ⦃ s => (∀ y ∈ s.val, Canonical y) ∧
      s.val.map Spec.BabyBear.toField =
        (List.range 8).map (fun j => (BabyBear.twoAdicGenerators[4]! ^ j)⁻¹) ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.INV_ROOTS_16.eq

/-- `ODD_FACTOR`, computed as `PRIME >> TWO_ADICITY`, is `15`, the odd `r` with
`p = r · 2^TWO_ADICITY + 1`. -/
theorem baby_bear.BabyBearParameters.ODD_FACTOR.spec :
    TwoAdicParams.ODD_FACTOR ⦃ r => r.val = 15 ∧
      (PRIME.val : ℤ) = r.val * 2 ^ TWO_ADICITY.val + 1 ⦄ :=
  Proofs.P3BabyBear.TwoAdicParams.ODD_FACTOR.spec

/-! ## `RelativelyPrimePower<7>` -/

/-- `exp_root_d` computes `x^(1/7)` as `exp_1725656503(x)`, and raising to the
power `1725656503` inverts `x ↦ x^7` on the BabyBear field
(`7 · 1725656503 ≡ 1 mod p - 1`). The first half is read off the model, so a
change of exponent upstream breaks this claim. The body of `exp_1725656503` is
opaque in the model, so the second half is about the exponent, not the
function. -/
theorem baby_bear.BabyBearParameters.exp_root_d.exponent :
    (∀ {R : Type} (inst : p3_field.field.PrimeCharacteristicRing R) (x : R),
      baby_bear.BabyBearParameters.Insts.P3_monty_31Data_traitsRelativelyPrimePower7.exp_root_d
          inst x =
        p3_field.exponentiation.exp_1725656503 inst x) ∧
    ∀ x : BabyBear.Field, (x ^ 1725656503) ^ 7 = x :=
  ⟨fun _ _ => rfl, BabyBear.pow_1725656503_pow_seven⟩

/-! ## Scalar arithmetic

The `u32` helpers of p3-monty-31's `utils`, which are extracted, at BabyBear's
parameters; then the `MontyField31` operators that wrap them, read as field
operations. `Add`, `Sub`, `Mul` and `Neg` are the extracted impl methods
(`MontyField31.Insts.CoreOpsArith…`); `halve`, which the extractor does not
translate (docs/extractor-issues.md, 4), is transcribed by hand in
`crates/monty-31/extraction/P3Monty31/Assumptions/Mirror.lean`. Every operator
claim assumes canonical inputs, as the Rust does, and gives a canonical output,
so the claims compose. -/

/-- Montgomery reduction: for `x < 2^32 · p`, `monty_reduce(x)` is the canonical
`r` with `r · 2^32 ≡ x (mod p)`. -/
theorem p3_monty_31.utils.monty_reduce.spec (x : Std.U64)
    (hx : x.val < 2 ^ 32 * BabyBear.fieldSize) :
    p3_monty_31.utils.monty_reduce MontyParams x ⦃ r => r.val < BabyBear.fieldSize ∧
      (r.val * 2 ^ 32) % BabyBear.fieldSize = x.val % BabyBear.fieldSize ⦄ := by
  rw [Proofs.P3BabyBear.fieldSize_eq] at *
  exact Proofs.P3BabyBear.utils.monty_reduce.spec x hx

/-- `from_monty(x)` is the canonical `r` with `r · 2^32 ≡ x (mod p)`: it takes a
value out of Montgomery form. -/
theorem p3_monty_31.utils.from_monty.spec (x : Std.U32) :
    p3_monty_31.utils.from_monty MontyParams x ⦃ r => r.val < BabyBear.fieldSize ∧
      (r.val * 2 ^ 32) % BabyBear.fieldSize = x.val % BabyBear.fieldSize ⦄ := by
  rw [Proofs.P3BabyBear.fieldSize_eq]
  exact Proofs.P3BabyBear.utils.from_monty.spec x

/-- For canonical `a` and `b`, `add(a, b)` is `(a + b) mod p`. -/
theorem p3_monty_31.utils.add.spec (a b : Std.U32) (ha : a.val < BabyBear.fieldSize)
    (hb : b.val < BabyBear.fieldSize) :
    p3_monty_31.utils.add MontyParams a b ⦃ r => r.val = (a.val + b.val) % BabyBear.fieldSize ⦄ := by
  rw [Proofs.P3BabyBear.fieldSize_eq] at *
  exact Proofs.P3BabyBear.utils.add.spec a b ha hb

/-- For canonical `a` and `b`, `sub(a, b)` is `(a - b) mod p`, computed as
`(a + p - b) mod p`. -/
theorem p3_monty_31.utils.sub.spec (a b : Std.U32) (ha : a.val < BabyBear.fieldSize)
    (hb : b.val < BabyBear.fieldSize) :
    p3_monty_31.utils.sub MontyParams a b
      ⦃ r => r.val = (a.val + BabyBear.fieldSize - b.val) % BabyBear.fieldSize ⦄ := by
  rw [Proofs.P3BabyBear.fieldSize_eq] at *
  exact Proofs.P3BabyBear.utils.sub.spec a b ha hb

/-- For canonical `a`, `halve_u32(a)` is the canonical `r` with `2r ≡ a (mod p)`. -/
theorem p3_monty_31.utils.halve_u32.spec (a : Std.U32) (ha : a.val < BabyBear.fieldSize) :
    p3_monty_31.utils.halve_u32 FieldParams a ⦃ r => r.val < BabyBear.fieldSize ∧
      (r.val * 2) % BabyBear.fieldSize = a.val ⦄ := by
  rw [Proofs.P3BabyBear.fieldSize_eq] at *
  exact Proofs.P3BabyBear.utils.halve_u32.spec a ha

/-- `a + b` on canonical BabyBear elements is canonical, and is the sum of the
field elements they stand for. -/
theorem baby_bear.BabyBear.add.toField (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithAddMontyField31MontyField31.add MontyParams a b
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = Spec.BabyBear.toField a + Spec.BabyBear.toField b ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.add.toField a b ha hb

/-- `a - b` on canonical BabyBear elements is canonical, and is the difference
of the field elements they stand for. -/
theorem baby_bear.BabyBear.sub.toField (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithSubMontyField31MontyField31.sub MontyParams a b
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = Spec.BabyBear.toField a - Spec.BabyBear.toField b ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.sub.toField a b ha hb

/-- `a * b` on canonical BabyBear elements is canonical, and is the product of
the field elements they stand for: the `u64` product does not overflow, and
Montgomery reduction removes the extra factor of `2^32`. -/
theorem baby_bear.BabyBear.mul.toField (a b : Element) (ha : Canonical a) (hb : Canonical b) :
    p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithMulMontyField31MontyField31.mul MontyParams a b
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = Spec.BabyBear.toField a * Spec.BabyBear.toField b ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.mul.toField a b ha hb

/-- `-a` on a canonical BabyBear element is canonical, and is the negation of
the field element it stands for. -/
theorem baby_bear.BabyBear.neg.toField (a : Element) (ha : Canonical a) :
    p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithNegMontyField31.neg FieldParams a
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = -Spec.BabyBear.toField a ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.neg.toField a ha

/-- `a.halve()` on a canonical BabyBear element is canonical, and is half the
field element it stands for. -/
theorem baby_bear.BabyBear.halve.toField (a : Element) (ha : Canonical a) :
    p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve FieldParams a
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c * 2 = Spec.BabyBear.toField a ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.halve.toField a ha

/-- `from_monty(a.value)`, the body of `as_canonical_u32`, is the canonical
`u32` representative of the field element `a` stands for, for any `a`. -/
theorem baby_bear.BabyBear.from_monty.toField (a : Element) :
    p3_monty_31.utils.from_monty MontyParams a.value
      ⦃ r => r.val < BabyBear.fieldSize ∧ (r.val : BabyBear.Field) = Spec.BabyBear.toField a ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.from_monty.toField a

/-- `BabyBear::sum_array::<N>(input)` on `N <= 2^33` canonical elements does not
panic, returns a canonical element, and that element is the sum of the field
elements the inputs stand for. `N` is the length of `input`, as the Rust
asserts.

This covers every arm: the explicit ones for `N <= 7` and the general one for
`N >= 8`, which adds the stored values in a `u64` and reduces once. The bound
`2^33` is what keeps that `u64` from overflowing; the Rust states it in a
comment and does not check it.

Not claimed: anything for `N > 2^33`. The arm for `N >= 8` is the body
pre-patch `monty-31/050` gives it. -/
theorem baby_bear.BabyBear.sum_array.toField (N : Std.Usize) (input : Slice Element)
    (hN : N.val = input.val.length) (hc : ∀ x ∈ input.val, Canonical x) (h33 : N.val ≤ 2 ^ 33) :
    p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array N
      FieldParams input
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c = (input.val.map Spec.BabyBear.toField).sum ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.sum_array.toField N input hN hc h33

/-- `BabyBear::dot_product::<N>(lhs, rhs)` on two arrays of `N <= 2^34`
canonical elements does not panic, returns a canonical element, and that
element is the dot product `Σ lhs[i] · rhs[i]` of the field elements the inputs
stand for.

This covers every arm: `N = 0`, the single product for `N = 1`, the `u64`
sums of products for `2 <= N <= 8` (with the wrapping correction of the
four-product sums for `N >= 5`), and the general arm for `N >= 9`, which adds
runs of four products in a `u64`, the runs in a `u128`, and reduces once. The
bound `2^34` is the method's own `const` assertion.

Not claimed: anything for `N > 2^34`. The arm for `N >= 9` is the body
pre-patch `monty-31/060` gives it. -/
theorem baby_bear.BabyBear.dot_product.toField {N : Std.Usize} (lhs rhs : Array Element N)
    (hl : ∀ x ∈ lhs.val, Canonical x) (hr : ∀ x ∈ rhs.val, Canonical x) (hN : N.val ≤ 2 ^ 34) :
    p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product
      FieldParams lhs rhs
      ⦃ c => Canonical c ∧ Spec.BabyBear.toField c =
        (List.zipWith (fun a b => Spec.BabyBear.toField a * Spec.BabyBear.toField b)
          lhs.val rhs.val).sum ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.dot_product.toField lhs rhs hl hr hN

/-! ## `BinomialExtensionData<D>`: the binomial extensions

BabyBear's extension fields of degree `D = 4, 5, 8` are `F[X] / (X ^ D - W)`.
The trait requires `X ^ D - W` to be irreducible (otherwise the quotient is not a
field), `DTH_ROOT` to be `W ^ ((p - 1) / D)`, `EXT_TWO_ADICITY` to be the
two-adicity of `p ^ D - 1`, and the `i`-th entry of
`TWO_ADIC_EXTENSION_GENERATORS` to be a primitive `2 ^ (TWO_ADICITY + 1 + i)`-th
root of unity. `ext_two_adic_generator(bits)` indexes that array at
`bits - TWO_ADICITY - 1` for `TWO_ADICITY < bits ≤ EXT_TWO_ADICITY`, so it has to
have `EXT_TWO_ADICITY - TWO_ADICITY` entries, and Plonky3's
`test_two_adic_generator_consistency` checks that the entries continue the base
field's chain of square roots: entry `0` squares to `TWO_ADIC_GENERATORS[TWO_ADICITY]`
and each later entry to the one before. Each extension element is read through
`Plonky3Lean.Spec.BabyBear.toExt` as an element of CompPoly's extension: `BabyBear.Ext4`, and
`Ext5`/`Ext8` staged in `ToCompPoly`. The claims that read elements also state that the
model's `W` is the `W` of that extension.

The degree-5 field has no two-adic extension generators: `p ^ 5 - 1` has the
same two-adicity as `p - 1`, and its `TWO_ADIC_EXTENSION_GENERATORS` is empty.

Not claimed: `EXT_GENERATOR`, a generator of each extension's multiplicative
group. Proving that needs the factorisation of `p ^ D - 1`, which is a much
larger computation than anything else here. -/

/-- `W = 11` for the degree-4 extension, stored canonically, and `X ^ 4 - W` is
irreducible over the BabyBear field, so `F[X] / (X ^ 4 - W)` is a field of order
`p ^ 4`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.W.irreducible :
    Ext4Params.W ⦃ w => Canonical w ∧ Spec.BabyBear.toField w = 11 ∧
      Irreducible (Polynomial.X ^ 4 - Polynomial.C (Spec.BabyBear.toField w)) ⦄ :=
  Proofs.P3BabyBear.Ext4Params.W.spec

/-- `DTH_ROOT` for the degree-4 extension is `W ^ ((p - 1) / 4)`, stored
canonically: the image of `X` under one application of Frobenius is
`DTH_ROOT · X`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.DTH_ROOT.spec :
    ∃ w r, Ext4Params.W = .ok w ∧ Ext4Params.DTH_ROOT = .ok r ∧ Canonical r ∧
      Spec.BabyBear.toField r = Spec.BabyBear.toField w ^ ((BabyBear.fieldSize - 1) / 4) :=
  Proofs.P3BabyBear.Ext4Params.DTH_ROOT.spec

/-- `EXT_TWO_ADICITY` for the degree-4 extension is the two-adicity of
`p ^ 4 - 1`: `2 ^ EXT_TWO_ADICITY` divides it and no higher power of `2` does. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.EXT_TWO_ADICITY.spec :
    Ext4Params.EXT_TWO_ADICITY ⦃ e => 2 ^ e.val ∣ PRIME.val ^ 4 - 1 ∧
      ¬ 2 ^ (e.val + 1) ∣ PRIME.val ^ 4 - 1 ⦄ :=
  Proofs.P3BabyBear.Ext4Params.EXT_TWO_ADICITY.spec

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-4 extension has
`EXT_TWO_ADICITY - TWO_ADICITY` entries, the number `ext_two_adic_generator`
indexes, and entry `i`, read as an element of `BabyBear.Ext4` (`F[X] / (X ^ 4 - W)`, whose
`W` is the model's), has order exactly `2 ^ (TWO_ADICITY + 1 + i)`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.TWO_ADIC_EXTENSION_GENERATORS.order :
    ∃ w t e, Ext4Params.W = .ok w ∧ Spec.BabyBear.toField w = BabyBear.ext4Params.W ∧
      Ext4Params.TWO_ADIC_EXTENSION_GENERATORS = .ok t ∧
      Ext4Params.EXT_TWO_ADICITY = .ok e ∧ TWO_ADICITY.val + t.val.length = e.val ∧
      ∀ i (h : i < t.val.length),
        orderOf (toExt BabyBear.ext4Params t.val[i]) = 2 ^ (TWO_ADICITY.val + 1 + i) :=
  Proofs.P3BabyBear.Ext4Params.TWO_ADIC_EXTENSION_GENERATORS.order

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-4 extension is, entry for entry
and coefficient for coefficient, `BabyBear.ext4TwoAdicGeneratorCoeffs`: the coefficients of
`BabyBear.ext4TwoAdicGenerators` in `BabyBear.Ext4`, whose orders and squaring chain the
two claims below restate. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.TWO_ADIC_EXTENSION_GENERATORS.eq_ext4TwoAdicGenerators :
    Ext4Params.TWO_ADIC_EXTENSION_GENERATORS ⦃ t =>
      t.val.map (fun row => row.val.map Spec.BabyBear.toField) =
        BabyBear.ext4TwoAdicGeneratorCoeffs ⦄ :=
  Proofs.P3BabyBear.Ext4Params.TWO_ADIC_EXTENSION_GENERATORS.eq

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-4 extension continues the base
field's two-adic generators: in `BabyBear.Ext4` (whose `W` is the model's), entry `0` squares to
`TWO_ADIC_GENERATORS[TWO_ADICITY]` (CompPoly's table, which
`TWO_ADIC_GENERATORS.eq_twoAdicGenerators` identifies with the model's), and each
later entry squares to the one before. This is the chain
`test_two_adic_generator_consistency` checks. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData4.TWO_ADIC_EXTENSION_GENERATORS.sq_succ :
    ∃ w t, Ext4Params.W = .ok w ∧ Spec.BabyBear.toField w = BabyBear.ext4Params.W ∧
      Ext4Params.TWO_ADIC_EXTENSION_GENERATORS = .ok t ∧
      let chain : List BabyBear.Ext4 :=
        CompPoly.Extension.Ext.ofBase BabyBear.twoAdicGenerators[TWO_ADICITY.val]! ::
          t.val.map (fun row => toExt BabyBear.ext4Params row)
      ∀ i (h : i + 1 < chain.length), chain[i + 1] ^ 2 = chain[i] :=
  Proofs.P3BabyBear.Ext4Params.TWO_ADIC_EXTENSION_GENERATORS.sq_succ

/-- `W = 2` for the degree-5 extension, stored canonically, and `X ^ 5 - W` is
irreducible over the BabyBear field, so `F[X] / (X ^ 5 - W)` is a field of order
`p ^ 5`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData5.W.irreducible :
    Ext5Params.W ⦃ w => Canonical w ∧ Spec.BabyBear.toField w = 2 ∧
      Irreducible (Polynomial.X ^ 5 - Polynomial.C (Spec.BabyBear.toField w)) ⦄ :=
  Proofs.P3BabyBear.Ext5Params.W.spec

/-- `DTH_ROOT` for the degree-5 extension is `W ^ ((p - 1) / 5)`, stored
canonically: the image of `X` under one application of Frobenius is
`DTH_ROOT · X`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData5.DTH_ROOT.spec :
    ∃ w r, Ext5Params.W = .ok w ∧ Ext5Params.DTH_ROOT = .ok r ∧ Canonical r ∧
      Spec.BabyBear.toField r = Spec.BabyBear.toField w ^ ((BabyBear.fieldSize - 1) / 5) :=
  Proofs.P3BabyBear.Ext5Params.DTH_ROOT.spec

/-- `EXT_TWO_ADICITY` for the degree-5 extension is the two-adicity of
`p ^ 5 - 1`: `2 ^ EXT_TWO_ADICITY` divides it and no higher power of `2` does. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData5.EXT_TWO_ADICITY.spec :
    Ext5Params.EXT_TWO_ADICITY ⦃ e => 2 ^ e.val ∣ PRIME.val ^ 5 - 1 ∧
      ¬ 2 ^ (e.val + 1) ∣ PRIME.val ^ 5 - 1 ⦄ :=
  Proofs.P3BabyBear.Ext5Params.EXT_TWO_ADICITY.spec

/-- `W = 11` for the degree-8 extension, stored canonically, and `X ^ 8 - W` is
irreducible over the BabyBear field, so `F[X] / (X ^ 8 - W)` is a field of order
`p ^ 8`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.W.irreducible :
    Ext8Params.W ⦃ w => Canonical w ∧ Spec.BabyBear.toField w = 11 ∧
      Irreducible (Polynomial.X ^ 8 - Polynomial.C (Spec.BabyBear.toField w)) ⦄ :=
  Proofs.P3BabyBear.Ext8Params.W.spec

/-- `DTH_ROOT` for the degree-8 extension is `W ^ ((p - 1) / 8)`, stored
canonically: the image of `X` under one application of Frobenius is
`DTH_ROOT · X`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.DTH_ROOT.spec :
    ∃ w r, Ext8Params.W = .ok w ∧ Ext8Params.DTH_ROOT = .ok r ∧ Canonical r ∧
      Spec.BabyBear.toField r = Spec.BabyBear.toField w ^ ((BabyBear.fieldSize - 1) / 8) :=
  Proofs.P3BabyBear.Ext8Params.DTH_ROOT.spec

/-- `EXT_TWO_ADICITY` for the degree-8 extension is the two-adicity of
`p ^ 8 - 1`: `2 ^ EXT_TWO_ADICITY` divides it and no higher power of `2` does. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.EXT_TWO_ADICITY.spec :
    Ext8Params.EXT_TWO_ADICITY ⦃ e => 2 ^ e.val ∣ PRIME.val ^ 8 - 1 ∧
      ¬ 2 ^ (e.val + 1) ∣ PRIME.val ^ 8 - 1 ⦄ :=
  Proofs.P3BabyBear.Ext8Params.EXT_TWO_ADICITY.spec

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-8 extension has
`EXT_TWO_ADICITY - TWO_ADICITY` entries, the number `ext_two_adic_generator`
indexes, and entry `i`, read as an element of `BabyBear.Ext8` (`F[X] / (X ^ 8 - W)`, whose
`W` is the model's), has order exactly `2 ^ (TWO_ADICITY + 1 + i)`. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.TWO_ADIC_EXTENSION_GENERATORS.order :
    ∃ w t e, Ext8Params.W = .ok w ∧ Spec.BabyBear.toField w = BabyBear.ext8Params.W ∧
      Ext8Params.TWO_ADIC_EXTENSION_GENERATORS = .ok t ∧
      Ext8Params.EXT_TWO_ADICITY = .ok e ∧ TWO_ADICITY.val + t.val.length = e.val ∧
      ∀ i (h : i < t.val.length),
        orderOf (toExt BabyBear.ext8Params t.val[i]) = 2 ^ (TWO_ADICITY.val + 1 + i) :=
  Proofs.P3BabyBear.Ext8Params.TWO_ADIC_EXTENSION_GENERATORS.order

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-8 extension is, entry for entry
and coefficient for coefficient, `BabyBear.ext8TwoAdicGeneratorCoeffs`: the coefficients of
`BabyBear.ext8TwoAdicGenerators` in `BabyBear.Ext8`, whose orders and squaring chain the
two claims below restate. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.TWO_ADIC_EXTENSION_GENERATORS.eq_ext8TwoAdicGenerators :
    Ext8Params.TWO_ADIC_EXTENSION_GENERATORS ⦃ t =>
      t.val.map (fun row => row.val.map Spec.BabyBear.toField) =
        BabyBear.ext8TwoAdicGeneratorCoeffs ⦄ :=
  Proofs.P3BabyBear.Ext8Params.TWO_ADIC_EXTENSION_GENERATORS.eq

/-- `TWO_ADIC_EXTENSION_GENERATORS` for the degree-8 extension continues the base
field's two-adic generators: in `BabyBear.Ext8` (whose `W` is the model's), entry `0` squares to
`TWO_ADIC_GENERATORS[TWO_ADICITY]` (CompPoly's table, which
`TWO_ADIC_GENERATORS.eq_twoAdicGenerators` identifies with the model's), and each
later entry squares to the one before. This is the chain
`test_two_adic_generator_consistency` checks. -/
theorem baby_bear.BabyBearParameters.BinomialExtensionData8.TWO_ADIC_EXTENSION_GENERATORS.sq_succ :
    ∃ w t, Ext8Params.W = .ok w ∧ Spec.BabyBear.toField w = BabyBear.ext8Params.W ∧
      Ext8Params.TWO_ADIC_EXTENSION_GENERATORS = .ok t ∧
      let chain : List BabyBear.Ext8 :=
        CompPoly.Extension.Ext.ofBase BabyBear.twoAdicGenerators[TWO_ADICITY.val]! ::
          t.val.map (fun row => toExt BabyBear.ext8Params row)
      ∀ i (h : i + 1 < chain.length), chain[i + 1] ^ 2 = chain[i] :=
  Proofs.P3BabyBear.Ext8Params.TWO_ADIC_EXTENSION_GENERATORS.sq_succ

/-! ## The Poseidon round-constant length assertions

`baby-bear/src/poseidon{1,2}.rs` check the length of each round-constant table
with an anonymous `const _: () = assert!(..)`. Aeneas extracts each one as a
`RustM Unit` computation: it builds the table (through `new_array` or
`new_2d_array`), takes its length, and asserts the comparison. Each claim
`… ⦃ _ => True ⦄` states that the computation does not panic. That is, the
table builds and the assertion holds. Nothing is said about the constants'
values.

All eleven assertions are claimed. Aeneas names the first in each module `_`
and the others `__N`, which post-patch 030 renames to `const_check_N`. -/

/-- The Poseidon1 assertion at `baby-bear/src/poseidon1.rs:66` holds: the
width-16 round-constant table `BABYBEAR_POSEIDON1_RC_16` has
`2 · HALF_FULL_ROUNDS + PARTIAL_ROUNDS_16 = 2 · 4 + 13 = 21` rows. -/
theorem poseidon1._.holds : poseidon1._ ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon1._.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:64` holds: the
width-16 initial external round constants,
`BABYBEAR_POSEIDON2_RC_16_EXTERNAL_INITIAL`, have `HALF_FULL_ROUNDS = 4` rows. -/
theorem poseidon2._.holds : poseidon2._ ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2._.holds

/-- The Poseidon1 assertion at `baby-bear/src/poseidon1.rs:70` holds: the
width-24 round-constant table `BABYBEAR_POSEIDON1_RC_24` has
`2 · HALF_FULL_ROUNDS + PARTIAL_ROUNDS_24 = 2 · 4 + 21 = 29` rows. -/
theorem poseidon1.const_check_1.holds : poseidon1.const_check_1 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon1.const_check_1.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:66` holds: the
width-16 final external round constants,
`BABYBEAR_POSEIDON2_RC_16_EXTERNAL_FINAL`, have `HALF_FULL_ROUNDS = 4` rows. -/
theorem poseidon2.const_check_1.holds : poseidon2.const_check_1 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_1.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:68` holds: the
width-16 internal round constants, `BABYBEAR_POSEIDON2_RC_16_INTERNAL`, number
`PARTIAL_ROUNDS_16 = 13`, one per partial round. -/
theorem poseidon2.const_check_2.holds : poseidon2.const_check_2 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_2.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:70` holds: the
width-24 initial external round constants,
`BABYBEAR_POSEIDON2_RC_24_EXTERNAL_INITIAL`, have `HALF_FULL_ROUNDS = 4`
rows. -/
theorem poseidon2.const_check_3.holds : poseidon2.const_check_3 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_3.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:72` holds: the
width-24 final external round constants,
`BABYBEAR_POSEIDON2_RC_24_EXTERNAL_FINAL`, have `HALF_FULL_ROUNDS = 4` rows. -/
theorem poseidon2.const_check_4.holds : poseidon2.const_check_4 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_4.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:74` holds: the
width-24 internal round constants, `BABYBEAR_POSEIDON2_RC_24_INTERNAL`, number
`PARTIAL_ROUNDS_24 = 21`, one per partial round. -/
theorem poseidon2.const_check_5.holds : poseidon2.const_check_5 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_5.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:76` holds: the
width-32 initial external round constants,
`BABYBEAR_POSEIDON2_RC_32_EXTERNAL_INITIAL`, have `HALF_FULL_ROUNDS = 4`
rows. -/
theorem poseidon2.const_check_6.holds : poseidon2.const_check_6 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_6.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:78` holds: the
width-32 final external round constants,
`BABYBEAR_POSEIDON2_RC_32_EXTERNAL_FINAL`, have `HALF_FULL_ROUNDS = 4` rows. -/
theorem poseidon2.const_check_7.holds : poseidon2.const_check_7 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_7.holds

/-- The Poseidon2 assertion at `baby-bear/src/poseidon2.rs:80` holds: the
width-32 internal round constants, `BABYBEAR_POSEIDON2_RC_32_INTERNAL`, number
`PARTIAL_ROUNDS_32 = 30`, one per partial round. -/
theorem poseidon2.const_check_8.holds : poseidon2.const_check_8 ⦃ _ => True ⦄ :=
  Proofs.P3BabyBear.poseidon2.const_check_8.holds

/-! ## The generic Monty31 claims apply

`Plonky3Lean.Claims.Monty31` holds for every parameter set that passes `MontyField31::new`'s checks.

These three claims say BabyBear's do, so every claim there applies at BabyBear. -/

/-- BabyBear's `MontyParameters` pass every check of `MontyField31::new`. -/
theorem baby_bear.BabyBearParameters.valid :
    Plonky3Lean.Spec.Monty31.Valid MontyParams 2013265921#u32 2281701377#u32 :=
  Proofs.P3BabyBear.valid

/-- BabyBear's `FieldParameters` keep `HALF_P_PLUS_1` at its default `(p + 1) / 2`. -/
theorem baby_bear.BabyBearParameters.fieldValid :
    Plonky3Lean.Spec.Monty31.FieldValid FieldParams 2013265921#u32 2281701377#u32 :=
  Proofs.P3BabyBear.fieldValid

/-- BabyBear's `FieldParameters` keep `MONTY_ZERO`, `MONTY_ONE` and `MONTY_TWO` at their defaults. -/
theorem baby_bear.BabyBearParameters.fieldDefaults :
    Plonky3Lean.Spec.Monty31.FieldDefaults FieldParams :=
  Proofs.P3BabyBear.fieldDefaults

/-! ## Inversion -/

/-- `try_inverse(a)` of a canonical BabyBear element: `None` for zero, and otherwise the inverse.

The inverse is stored canonically, and its product with `a` is `1` in the field.

BabyBear's prime is above `2^30`, which the generic inversion claim needs. -/
theorem baby_bear.BabyBear.try_inverse.toField (a : Element) (ha : Canonical a) :
    p3_monty_31.monty_31.MontyField31.try_inverse FieldParams a ⦃ r =>
      (Spec.BabyBear.toField a = 0 → r = none) ∧
      (Spec.BabyBear.toField a ≠ 0 → ∃ c, r = some c ∧ Canonical c ∧
        Spec.BabyBear.toField c * Spec.BabyBear.toField a = 1) ⦄ :=
  Proofs.P3BabyBear.baby_bear.BabyBear.try_inverse.toField a ha

end Plonky3Lean.Claims.P3BabyBear
