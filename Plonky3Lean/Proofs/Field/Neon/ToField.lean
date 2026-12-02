module

public import Plonky3Lean.Proofs.Field.Neon.Packing
public import Plonky3Lean.Proofs.Field.Monty31.Arith

@[expose] public section

/-!
# Packed Monty31 on NEON: the packed operations as field operations

`Plonky3Lean.Proofs.Neon` shows that lane `i` of each packed result is the portable scalar
operator on lane `i` of the inputs. Composed here with the scalar results of
`Plonky3Lean.Proofs.Monty31`, lane `i` stands for the field operation in `ZMod P`, for any valid
parameters with `PRIME = P`. A field instantiates these at its own parameters.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed.Neon
open Plonky3Lean.Spec.Monty31 (Element)

namespace Plonky3Lean.Proofs.Neon

open p3_monty_31_neon
variable {PMP : Type} {inst : data_traits.PackedMontyParameters PMP} {p mu : Std.U32} {P : ℕ}

/-- Packed `x + y` on canonical lanes: every lane is canonical, and lane `i` stands for
`x[i] + y[i]` in `ZMod P`. -/
theorem add.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedNeon PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    aarch64_neon.packing.PackedMontyField31Neon.Insts.CoreOpsArithAddPackedMontyField31NeonPackedMontyField31Neon.add
      inst x y ⦃ z => ∀ i : Fin 4, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] =
          Spec.Monty31.toField P (toVector x)[i] + Spec.Monty31.toField P (toVector y)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (add.lanewise hv x y hx hy) fun z hz i => ?_
  have h := Monty31.monty_31.MontyField31.add.toField hv.monty rfl _ _ (hx i) (hy i)
  rw [hz.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- Packed `x - y` on canonical lanes: every lane is canonical, and lane `i` stands for
`x[i] - y[i]` in `ZMod P`. -/
theorem sub.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedNeon PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    aarch64_neon.packing.PackedMontyField31Neon.Insts.CoreOpsArithSubPackedMontyField31NeonPackedMontyField31Neon.sub
      inst x y ⦃ z => ∀ i : Fin 4, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] =
          Spec.Monty31.toField P (toVector x)[i] - Spec.Monty31.toField P (toVector y)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (sub.lanewise hv x y hx hy) fun z hz i => ?_
  have h := Monty31.monty_31.MontyField31.sub.toField hv.monty rfl _ _ (hx i) (hy i)
  rw [hz.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- Packed `x * y` on canonical lanes: every lane is canonical, and lane `i` stands for
`x[i] * y[i]` in `ZMod P`. -/
theorem mul.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedNeon PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    aarch64_neon.packing.PackedMontyField31Neon.Insts.CoreOpsArithMulPackedMontyField31NeonPackedMontyField31Neon.mul
      inst x y ⦃ z => ∀ i : Fin 4, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] =
          Spec.Monty31.toField P (toVector x)[i] * Spec.Monty31.toField P (toVector y)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (mul.lanewise hv x y hx hy) fun z hz i => ?_
  have h := Monty31.monty_31.MontyField31.mul.toField hv.monty rfl _ _ (hx i) (hy i)
  rw [hz.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- Packed `-x` on canonical lanes: every lane is canonical, and lane `i` stands for `-x[i]` in
`ZMod P`. -/
theorem neg.toField (hv : Valid inst p mu) (hP : p.val = P) {mu' : Std.U32}
    (finst : p3_monty_31.data_traits.FieldParameters PMP) (hf : Spec.Monty31.FieldValid finst p mu')
    (hz : finst.MONTY_ZERO ⦃ z => Spec.Monty31.Canonical P z ∧ Spec.Monty31.toField P z = 0 ⦄)
    (x : PackedNeon PMP) (hx : Canonical P x) :
    aarch64_neon.packing.PackedMontyField31Neon.Insts.CoreOpsArithNegPackedMontyField31Neon.neg
      inst x ⦃ z => ∀ i : Fin 4, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] = -Spec.Monty31.toField P (toVector x)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (neg.lanewise hv finst hf hz x hx) fun z hz' i => ?_
  have h := Monty31.monty_31.MontyField31.neg.toField hf rfl hz _ (hx i)
  rw [hz'.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- `halve_neon(v)` on a vector with canonical lanes: its lanes are canonical, and lane `i`
stands for half of lane `i` in `ZMod P`. -/
theorem halve_neon.toField {mu' : Std.U32} (hv : Valid inst p mu) (hP : p.val = P)
    (finst : p3_monty_31.data_traits.FieldParameters PMP) (hf : Spec.Monty31.FieldValid finst p mu')
    (v : U32x4) (hvs : FromVectorSafe P v) :
    aarch64_neon.utils.halve_neon inst v ⦃ r => FromVectorSafe P r ∧ ∀ i : Fin 4,
      Spec.Monty31.toField P (⟨lane r i, ()⟩ : Element PMP) * 2 =
        Spec.Monty31.toField P (⟨lane v i, ()⟩ : Element PMP) ⦄ := by
  subst hP
  refine WP.spec_mono (halve_neon.lanewise hv finst hf v hvs) fun r hr => ⟨hr.1, fun i => ?_⟩
  have h := Monty31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve.toField
    hf rfl ⟨lane v i, ()⟩ (hvs i)
  rw [hr.2 i] at h
  simp only [WP.spec_ok] at h
  exact h.2

end Plonky3Lean.Proofs.Neon
