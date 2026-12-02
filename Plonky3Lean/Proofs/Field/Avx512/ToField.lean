module

public import Plonky3Lean.Proofs.Field.Avx512.Packing
public import Plonky3Lean.Proofs.Field.Monty31.Arith

@[expose] public section

/-!
# Packed Monty31 on AVX-512: the packed operations as field operations

`Plonky3Lean.Proofs.Avx512` shows that lane `i` of each packed result is the portable scalar
operator on lane `i` of the inputs. Composed here with the scalar results of
`Plonky3Lean.Proofs.Monty31`, lane `i` stands for the field operation in `ZMod P`, for any valid
parameters with `PRIME = P`. A field instantiates these at its own parameters.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed.Avx512
open Plonky3Lean.Spec.Monty31 (Element)

namespace Plonky3Lean.Proofs.Avx512

open p3_monty_31_avx512
variable {PMP : Type} {inst : data_traits.PackedMontyParameters PMP} {p mu : Std.U32} {P : ℕ}

/-- Packed `x + y` on canonical lanes: every lane is canonical, and lane `i` stands for
`x[i] + y[i]` in `ZMod P`. -/
theorem add.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx512 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx512.packing.PackedMontyField31AVX512.Insts.CoreOpsArithAddPackedMontyField31AVX512PackedMontyField31AVX512.add
      inst x y ⦃ z => ∀ i : Fin 16, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
theorem sub.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx512 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx512.packing.PackedMontyField31AVX512.Insts.CoreOpsArithSubPackedMontyField31AVX512PackedMontyField31AVX512.sub
      inst x y ⦃ z => ∀ i : Fin 16, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
theorem mul.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx512 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx512.packing.PackedMontyField31AVX512.Insts.CoreOpsArithMulPackedMontyField31AVX512PackedMontyField31AVX512.mul
      inst x y ⦃ z => ∀ i : Fin 16, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
    (x : PackedAvx512 PMP) (hx : Canonical P x) :
    x86_64_avx512.packing.PackedMontyField31AVX512.Insts.CoreOpsArithNegPackedMontyField31AVX512.neg
      inst x ⦃ z => ∀ i : Fin 16, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] = -Spec.Monty31.toField P (toVector x)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (neg.lanewise hv finst hf hz x hx) fun z hz' i => ?_
  have h := Monty31.monty_31.MontyField31.neg.toField hf rfl hz _ (hx i)
  rw [hz'.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- `halve_avx512(v)` on a vector with canonical lanes: its lanes are canonical, and lane `i`
stands for half of lane `i` in `ZMod P`. -/
theorem halve_avx512.toField {MP : Type} (minst : data_traits.MontyParameters MP)
    {p mu mu' : Std.U32} {P : ℕ} (hv : Spec.Monty31.Valid (toPortable minst) p mu)
    (hp1 : p.val + 1 < 2 ^ 31) (hP : p.val = P)
    (finst : p3_monty_31.data_traits.FieldParameters MP) (hf : Spec.Monty31.FieldValid finst p mu')
    (v : M512i) (hvs : FromVectorSafe P v) :
    x86_64_avx512.utils.halve_avx512 minst v ⦃ r => FromVectorSafe P r ∧ ∀ i : Fin 16,
      Spec.Monty31.toField P (⟨lane r i, ()⟩ : Element MP) * 2 =
        Spec.Monty31.toField P (⟨lane v i, ()⟩ : Element MP) ⦄ := by
  subst hP
  refine WP.spec_mono (halve_avx512.lanewise minst hv hp1 finst hf v hvs) fun r hr =>
    ⟨hr.1, fun i => ?_⟩
  have h := Monty31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve.toField
    hf rfl ⟨lane v i, ()⟩ (hvs i)
  rw [hr.2 i] at h
  simp only [WP.spec_ok] at h
  exact h.2

end Plonky3Lean.Proofs.Avx512
