module

public import Plonky3Lean.Proofs.Poseidon2.BabyBearInternal

@[expose] public section

/-!
# BabyBear's Poseidon2: claims

What this repository asserts about the scalar Poseidon2 permutation of BabyBear, at the Plonky3
commit pinned in `plonky3/`. The specification is `Plonky3Lean.Spec.Poseidon2`: the permutation
of the Poseidon2 paper (ePrint 2023/323), with BabyBear's internal matrices `J + Diag(V)` as
`baby-bear/src/poseidon2.rs` documents them.

Claimed: `BabyBearInternalLayerParameters::internal_layer_mat_mul`, at widths 16, 24 and 32, is
the internal matrix on entries `1..` of the state. The function is extracted as written, generic
over `R: PrimeCharacteristicRing`, and each claim holds for every dictionary that computes in a
field (`Spec.Poseidon2.Models`).

Not claimed:

- **The permutation.** Nothing here is about `Poseidon2::permute_mut`, the external layer
  (`mds_light_permutation`, `MDSMat4`), the rounds, the S-box, or the loop over the round
  constants. None of that code extracts (`docs/extractor-issues.md` 32), and no claim is stated
  against `Spec.Poseidon2.permute`.
- **Entry `0` and the sum.** `internal_layer_mat_mul` takes the sum of the state from its caller
  and leaves entry `0` to it. That the caller passes the right sum and sets entry `0` to
  `sum + V[0] · s[0]` is not claimed; `Spec.Poseidon2.internalLinear_cons` says that is what makes
  the result `(J + Diag(V)) · s`.
- **BabyBear's own arithmetic in these functions.** The model has no `PrimeCharacteristicRing`
  dictionary for `MontyField31` (`docs/extractor-issues.md` 9), so the claims are not instantiated
  at BabyBear's `add`, `sub`, `double`, `halve` and `div_2exp_u64`. They say what the generic code
  does with a ring whose operations are correct.
- **That the matrices are the right ones.** `V` is copied from the comments beside the code. That
  `J + Diag(V)` is invertible, or meets the paper's conditions on an internal matrix, is not
  claimed.
- The packed (SIMD) Poseidon2 layers, the round constants' values, and Poseidon1.
-/

open Aeneas Aeneas.Std CoreModels
open p3_baby_bear
open Plonky3Lean.Spec.Poseidon2

namespace Plonky3Lean.Claims.P3BabyBear

variable {R F : Type} [Field F] {inst : p3_field.field.PrimeCharacteristicRing R}
  {toF : R → F} {good : Set R}

/-- `internal_layer_mat_mul` at width 16, on a ring that computes in a field `F`: it does not
panic, and with `V = [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/4, 1/8, 1/2^27, -1/2^8, -1/16,
-1/2^27]` entry `i >= 1` of the result is `sum + V[i] · state[i]`, read in `F`. Entry `0` is
unchanged.

`sum` is whatever the caller passes; when it is the sum of the state, entries `1..` are those of
`(J + Diag(V)) · state`. -/
theorem poseidon2.BabyBearInternalLayerParameters.internal_layer_mat_mul_16.linear
    (h : Models inst toF good) (state : Array R 16#usize) (sum : R)
    (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters16.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag16 F) (toF sum) (state.val.map toF) ⦄ :=
  Proofs.Poseidon2.internal_layer_mat_mul_16.spec h state sum hs hsum

/-- `internal_layer_mat_mul` at width 24, on a ring that computes in a field `F`: it does not
panic, and with `V = [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/4, 1/8, 1/16, 1/2^7, 1/2^9,
1/2^27, -1/2^8, -1/4, -1/8, -1/16, -1/32, -1/64, -1/2^7, -1/2^27]` entry `i >= 1` of the result is
`sum + V[i] · state[i]`, read in `F`. Entry `0` is unchanged. -/
theorem poseidon2.BabyBearInternalLayerParameters.internal_layer_mat_mul_24.linear
    (h : Models inst toF good) (state : Array R 24#usize) (sum : R)
    (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters24.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag24 F) (toF sum) (state.val.map toF) ⦄ :=
  Proofs.Poseidon2.internal_layer_mat_mul_24.spec h state sum hs hsum

/-- `internal_layer_mat_mul` at width 32, on a ring that computes in a field `F`: it does not
panic, and with `V = [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/4, 1/8, 1/16, 1/32, 1/64, 1/2^7,
1/2^9, 1/2^10, 1/2^12, 1/2^27, -1/2^8, -1/4, -1/8, -1/16, -1/32, -1/64, -1/2^7, -1/2^9, -1/2^10,
-1/2^12, -1/2^14, -1/2^27]` entry `i >= 1` of the result is `sum + V[i] · state[i]`, read in `F`.
Entry `0` is unchanged. -/
theorem poseidon2.BabyBearInternalLayerParameters.internal_layer_mat_mul_32.linear
    (h : Models inst toF good) (state : Array R 32#usize) (sum : R)
    (hs : ∀ x ∈ state.val, x ∈ good) (hsum : sum ∈ good) :
    poseidon2.BabyBearInternalLayerParameters.Insts.P3_monty_31Poseidon2InternalLayerBaseParametersBabyBearParameters32.internal_layer_mat_mul
      inst state sum ⦃ out => (∀ x ∈ out.val, x ∈ good) ∧
        out.val.map toF =
          internalLinearTail (babyBearDiag32 F) (toF sum) (state.val.map toF) ⦄ :=
  Proofs.Poseidon2.internal_layer_mat_mul_32.spec h state sum hs hsum

end Plonky3Lean.Claims.P3BabyBear
