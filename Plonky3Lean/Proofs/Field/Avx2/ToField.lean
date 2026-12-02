module

public import Plonky3Lean.Proofs.Field.Avx2.Packing
public import Plonky3Lean.Proofs.Field.Avx2.Dot
public import Plonky3Lean.Proofs.Field.Monty31.Arith

@[expose] public section

/-!
# Packed Monty31 on AVX2: the packed operations as field operations

`Plonky3Lean.Proofs.Avx2` shows that lane `i` of each packed result is the portable scalar
operator on lane `i` of the inputs. Composed here with the scalar results of
`Plonky3Lean.Proofs.Monty31`, lane `i` stands for the field operation in `ZMod P`, for any valid
parameters with `PRIME = P`. A field instantiates these at its own parameters.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed
open Plonky3Lean.Spec.Monty31 (Element)

namespace Plonky3Lean.Proofs.Avx2

open p3_monty_31_avx2
variable {PMP : Type} {inst : data_traits.PackedMontyParameters PMP} {p mu : Std.U32} {P : ℕ}

/-- Packed `x + y` on canonical lanes: every lane is canonical, and lane `i` stands for
`x[i] + y[i]` in `ZMod P`. -/
theorem add.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx2 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx2.packing.PackedMontyField31AVX2.Insts.CoreOpsArithAddPackedMontyField31AVX2PackedMontyField31AVX2.add
      inst x y ⦃ z => ∀ i : Fin 8, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
theorem sub.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx2 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx2.packing.PackedMontyField31AVX2.Insts.CoreOpsArithSubPackedMontyField31AVX2PackedMontyField31AVX2.sub
      inst x y ⦃ z => ∀ i : Fin 8, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
theorem mul.toField (hv : Valid inst p mu) (hP : p.val = P) (x y : PackedAvx2 PMP)
    (hx : Canonical P x) (hy : Canonical P y) :
    x86_64_avx2.packing.PackedMontyField31AVX2.Insts.CoreOpsArithMulPackedMontyField31AVX2PackedMontyField31AVX2.mul
      inst x y ⦃ z => ∀ i : Fin 8, Spec.Monty31.Canonical P (toVector z)[i] ∧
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
    (x : PackedAvx2 PMP) (hx : Canonical P x) :
    x86_64_avx2.packing.PackedMontyField31AVX2.Insts.CoreOpsArithNegPackedMontyField31AVX2.neg
      inst x ⦃ z => ∀ i : Fin 8, Spec.Monty31.Canonical P (toVector z)[i] ∧
        Spec.Monty31.toField P (toVector z)[i] = -Spec.Monty31.toField P (toVector x)[i] ⦄ := by
  subst hP
  refine WP.spec_mono (neg.lanewise hv finst hf hz x hx) fun z hz' i => ?_
  have h := Monty31.monty_31.MontyField31.neg.toField hf rfl hz _ (hx i)
  rw [hz'.2 i] at h
  simp only [WP.spec_ok] at h
  exact h

/-- `halve_avx2(v)` on a vector with canonical lanes: its lanes are canonical, and lane `i`
stands for half of lane `i` in `ZMod P`. -/
theorem halve_avx2.toField {MP : Type} (minst : data_traits.MontyParameters MP)
    {p mu mu' : Std.U32} {P : ℕ} (hv : Spec.Monty31.Valid (toPortable minst) p mu)
    (hp1 : p.val + 1 < 2 ^ 31) (hP : p.val = P)
    (finst : p3_monty_31.data_traits.FieldParameters MP) (hf : Spec.Monty31.FieldValid finst p mu')
    (v : M256i) (hvs : FromVectorSafe P v) :
    x86_64_avx2.utils.halve_avx2 minst v ⦃ r => FromVectorSafe P r ∧ ∀ i : Fin 8,
      Spec.Monty31.toField P (⟨lane r i, ()⟩ : Element MP) * 2 =
        Spec.Monty31.toField P (⟨lane v i, ()⟩ : Element MP) ⦄ := by
  subst hP
  refine WP.spec_mono (halve_avx2.lanewise minst hv hp1 finst hf v hvs) fun r hr =>
    ⟨hr.1, fun i => ?_⟩
  have h := Monty31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve.toField
    hf rfl ⟨lane v i, ()⟩ (hvs i)
  rw [hr.2 i] at h
  simp only [WP.spec_ok] at h
  exact h.2

/-- A packed dot product's lane-wise congruence, read in `ZMod P`: lane `i` stands for
`Σ_k lhs[k]_i · rhs[k]_i`. `hR` says `2^32` is invertible in `ZMod P`. -/
theorem dot_toField {MP : Type} {p : Std.U32} {P : ℕ} (hP : p.val = P)
    (hR : (2 ^ 32 : ZMod P) * (2 ^ 32 : ZMod P)⁻¹ = 1)
    {N : Std.Usize} {m : RustM M256i} (lhs rhs : Std.Array (PackedAvx2 MP) N)
    (h : ∃ v, m = .ok v ∧ FromVectorSafe p.val v ∧ ∀ i : Fin 8,
      (lane v i).val * 2 ^ 32 % p.val =
        (∑ k : Fin N.val, (toVector (lhs.val[k.val]'(by simp)))[i].value.val *
          (toVector (rhs.val[k.val]'(by simp)))[i].value.val) % p.val) :
    m ⦃ v => FromVectorSafe P v ∧ ∀ i : Fin 8,
      Spec.Monty31.toField P (⟨lane v i, ()⟩ : Element MP) = ∑ k : Fin N.val,
        Spec.Monty31.toField P (toVector (lhs.val[k.val]'(by simp)))[i] *
          Spec.Monty31.toField P (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ := by
  subst hP
  obtain ⟨v, hm, hs, hl⟩ := h
  rw [hm, WP.spec_ok]
  refine ⟨hs, fun i => ?_⟩
  unfold Spec.Monty31.toField
  have hc : ((lane v i).val : ZMod p.val) * 2 ^ 32 =
      ∑ k : Fin N.val, ((toVector (lhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val) *
        ((toVector (rhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val) := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hl i)
    push_cast at h
    rw [show (2 : ZMod p.val) ^ 32 = 4294967296 by norm_num]
    exact h
  have hsum : ∑ k : Fin N.val,
      ((toVector (lhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val) *
        (2 ^ 32 : ZMod p.val)⁻¹ *
      (((toVector (rhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val) *
        (2 ^ 32 : ZMod p.val)⁻¹) =
      (∑ k : Fin N.val, ((toVector (lhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val) *
        ((toVector (rhs.val[k.val]'(by simp)))[i].value.val : ZMod p.val)) *
        ((2 ^ 32 : ZMod p.val)⁻¹ * (2 ^ 32 : ZMod p.val)⁻¹) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, ← hc]
  calc ((lane v i).val : ZMod p.val) * (2 ^ 32 : ZMod p.val)⁻¹
      = ((lane v i).val : ZMod p.val) * (2 ^ 32 : ZMod p.val)⁻¹ *
          ((2 ^ 32 : ZMod p.val) * (2 ^ 32 : ZMod p.val)⁻¹) := by rw [hR, mul_one]
    _ = ((lane v i).val : ZMod p.val) * 2 ^ 32 *
          ((2 ^ 32 : ZMod p.val)⁻¹ * (2 ^ 32 : ZMod p.val)⁻¹) := by ring

end Plonky3Lean.Proofs.Avx2
