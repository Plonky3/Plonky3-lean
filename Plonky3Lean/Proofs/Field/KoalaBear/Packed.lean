module

public import Plonky3Lean.Proofs.Field.KoalaBear.Generic
public import Plonky3Lean.Proofs.Field.KoalaBear.Constants

@[expose] public section

/-!
# KoalaBear: what the packed backends need of the scalar parameters

The packed results of `Plonky3Lean.Proofs.{Avx2,Neon,Avx512}` are stated at a prime `p` and a
`MONTY_MU` given as `u32` literals, since `PACKED_P` and `PACKED_MU` repeat literals. This
restates KoalaBear's scalar validity at the literals `p = 2130706433 = 2^31 - 2^24 + 1` and
`MONTY_MU = 2164260865`.
-/

open Aeneas Aeneas.Std CoreModels
open p3_koala_bear
open Plonky3Lean.Spec.KoalaBear

namespace Plonky3Lean.Proofs.P3KoalaBear.Packed

/-- `KoalaBearParameters::PRIME` is `0x7f000001`. -/
theorem prime_eq : PRIME = 2130706433#u32 := by
  unfold PRIME koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.PRIME
  rfl

/-- `KoalaBearParameters::MONTY_MU` is `0x81000001`. -/
theorem monty_mu_eq : MONTY_MU = 2164260865#u32 := by
  unfold MONTY_MU koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.MONTY_MU
  rfl

/-- The literal prime is CompPoly's `KoalaBear.fieldSize`. -/
theorem prime_val : (2130706433#u32 : Std.U32).val = KoalaBear.fieldSize := by
  rw [← prime_eq]; exact koala_bear.KoalaBearParameters.PRIME.eq_fieldSize

/-- KoalaBear's `MontyParameters` are valid, at the literals. -/
theorem valid : Spec.Monty31.Valid MontyParams 2130706433#u32 2164260865#u32 := by
  have h := MontyParams.valid
  rwa [prime_eq, monty_mu_eq] at h

/-- KoalaBear's `FieldParameters` are valid, at the literals. -/
theorem fieldValid : Spec.Monty31.FieldValid FieldParams 2130706433#u32 2164260865#u32 := by
  have h := FieldParams.valid
  rwa [prime_eq, monty_mu_eq] at h

/-- `MONTY_ZERO` is canonical and stands for zero. -/
theorem monty_zero :
    FieldParams.MONTY_ZERO ⦃ z => Spec.Monty31.Canonical KoalaBear.fieldSize z ∧
      Spec.Monty31.toField KoalaBear.fieldSize z = 0 ⦄ :=
  FieldParams.MONTY_ZERO.toField

/-- `2^32`, the Montgomery radix, is invertible in `KoalaBear.Field`. -/
theorem two_pow_32_inv :
    (2 ^ 32 : ZMod KoalaBear.fieldSize) * (2 ^ 32 : ZMod KoalaBear.fieldSize)⁻¹ = 1 := by
  have h : (2 ^ 32 : KoalaBear.Field) ≠ 0 := by decide
  exact mul_inv_cancel₀ h

end Plonky3Lean.Proofs.P3KoalaBear.Packed
