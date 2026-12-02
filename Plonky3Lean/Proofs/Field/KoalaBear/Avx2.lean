module

public import Plonky3Lean.Proofs.Field.Avx2.ToField
public import Plonky3Lean.Proofs.Field.KoalaBear.Packed

@[expose] public section

/-!
# KoalaBear: the AVX2 packed arithmetic, at KoalaBear's parameters

The generic results of `Plonky3Lean.Proofs.Avx2`, at the dictionaries the koala-bear variant
(`P3KoalaBearAvx2`) extracts for `KoalaBearParameters`: the variant's `MontyParameters`
dictionary is P3KoalaBear's `MontyParams` (`KoalaBearMontyParamsAvx2.toPortable`, the bridge),
and `PACKED_P` and `PACKED_MU` hold `PRIME` and `MONTY_MU` in every lane (`packedValid`).

Lane `i` of each packed result is the portable scalar operator on lane `i` of the inputs, and so
stands for the field operation on lane `i`, in CompPoly's `KoalaBear.Field`.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed
open Plonky3Lean.Spec.KoalaBear (MontyParams FieldParams Element Canonical toField)

namespace Plonky3Lean.Proofs.P3KoalaBear.Avx2

/-- The bridge: the variant's `MontyParameters` dictionary for `KoalaBearParameters`, read as
P3Monty31's record, is P3KoalaBear's `MontyParams`. The constants are bound to P3KoalaBear's,
the derived impls are P3KoalaBear's, and `MONTY_MASK` is the trait default in both. -/
theorem KoalaBearMontyParamsAvx2.toPortable : toPortable KoalaBearMontyParamsAvx2 = MontyParams := by
  unfold Spec.Packed.toPortable KoalaBearMontyParamsAvx2 MontyParams
  rw [p3_koala_bear_avx2.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters,
    p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters]
  rfl

theorem lanes_of_repeat (x : Std.U32) (d : M256i) (hdx : ∀ y ∈ d.val, y = x) (i : Fin 8) :
    lane d i = x := by
  have hi : i.val < d.val.length := by rw [Avx2.V.len]; exact i.isLt
  simp only [lane, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hdx _ (List.getElem_mem hi)

/-- KoalaBear's AVX2 parameters are valid: `PACKED_P` and `PACKED_MU` are `PRIME` and `MONTY_MU`
in every lane. -/
theorem packedValid : Valid KoalaBearPackedParams 2130706433#u32 2164260865#u32 where
  monty := by
    show Spec.Monty31.Valid (toPortable KoalaBearMontyParamsAvx2) _ _
    rw [KoalaBearMontyParamsAvx2.toPortable]; exact Packed.valid
  packed_p := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 8#usize core.U32.Insts.CoreCloneClone (fun _ => rfl)
      2130706433#u32
    refine ⟨d, ?_, lanes_of_repeat _ d hdx⟩
    show p3_koala_bear_avx2.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx2PackingMontyParametersAVX2.PACKED_P = _
    unfold p3_koala_bear_avx2.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx2PackingMontyParametersAVX2.PACKED_P
    rw [hd, bind_ok]; rfl
  packed_mu := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 8#usize core.U32.Insts.CoreCloneClone (fun _ => rfl)
      2164260865#u32
    refine ⟨d, ?_, lanes_of_repeat _ d hdx⟩
    show p3_koala_bear_avx2.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx2PackingMontyParametersAVX2.PACKED_MU = _
    unfold p3_koala_bear_avx2.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx2PackingMontyParametersAVX2.PACKED_MU
    rw [hd, bind_ok]; rfl

/-! ## Lane `i` is the scalar operator on lane `i` -/

open p3_monty_31_avx2.x86_64_avx2.packing.PackedMontyField31AVX2.Insts

theorem add.lanewise (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31AVX2PackedMontyField31AVX2.add KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 8, Canonical (toVector z)[i]) ∧ ∀ i : Fin 8,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithAddMontyField31MontyField31.add
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx2.add.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx2.toPortable] at h
  exact h

theorem sub.lanewise (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31AVX2PackedMontyField31AVX2.sub KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 8, Canonical (toVector z)[i]) ∧ ∀ i : Fin 8,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithSubMontyField31MontyField31.sub
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx2.sub.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx2.toPortable] at h
  exact h

theorem mul.lanewise (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31AVX2PackedMontyField31AVX2.mul KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 8, Canonical (toVector z)[i]) ∧ ∀ i : Fin 8,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithMulMontyField31MontyField31.mul
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx2.mul.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx2.toPortable] at h
  exact h

theorem neg.lanewise (x : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31AVX2.neg KoalaBearPackedParams x
      ⦃ z => (∀ i : Fin 8, Canonical (toVector z)[i]) ∧ ∀ i : Fin 8,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithNegMontyField31.neg
          FieldParams (toVector x)[i] = .ok (toVector z)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.neg.lanewise packedValid FieldParams Packed.fieldValid Packed.monty_zero x hx

/-- `halve_avx2(v)`, the vector `PackedMontyField31AVX2::halve` passes to `from_vector`, for `v`
with canonical lanes: its lanes are canonical, and lane `i` is the scalar `halve` of lane `i`. -/
theorem halve_avx2.lanewise (v : M256i) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_avx2.x86_64_avx2.utils.halve_avx2 KoalaBearMontyParamsAvx2 v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 8,
        p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve
          FieldParams ⟨lane v i, ()⟩ = .ok ⟨lane r i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.halve_avx2.lanewise KoalaBearMontyParamsAvx2
    (by rw [KoalaBearMontyParamsAvx2.toPortable]; exact Packed.valid) (by decide) FieldParams Packed.fieldValid v hv

/-! ## As field elements -/

theorem add.toField (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31AVX2PackedMontyField31AVX2.add KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 8, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] + toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.add.toField packedValid Packed.prime_val x y hx hy

theorem sub.toField (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31AVX2PackedMontyField31AVX2.sub KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 8, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] - toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.sub.toField packedValid Packed.prime_val x y hx hy

theorem mul.toField (x y : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31AVX2PackedMontyField31AVX2.mul KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 8, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] * toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.mul.toField packedValid Packed.prime_val x y hx hy

theorem neg.toField (x : PackedKoalaBearAVX2) (hx : ∀ i : Fin 8, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31AVX2.neg KoalaBearPackedParams x
      ⦃ z => ∀ i : Fin 8, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = -toField (toVector x)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.neg.toField packedValid Packed.prime_val FieldParams Packed.fieldValid Packed.monty_zero x hx

theorem halve_avx2.toField (v : M256i) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_avx2.x86_64_avx2.utils.halve_avx2 KoalaBearMontyParamsAvx2 v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 8,
        toField ⟨lane r i, ()⟩ * 2 = toField ⟨lane v i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.halve_avx2.toField KoalaBearMontyParamsAvx2
    (by rw [KoalaBearMontyParamsAvx2.toPortable]; exact Packed.valid) (by decide) Packed.prime_val FieldParams Packed.fieldValid v hv

/-! ## Dot products -/

theorem dot_product_2.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 2#usize)
    (hl : ∀ k : Fin 2, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp; omega)))[i])
    (hr : ∀ k : Fin 2, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp; omega)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_2 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 2,
          toField (toVector (lhs.val[k.val]'(by simp; omega)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp; omega)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot2.packed packedValid hI lhs rhs hl hr)

theorem dot_product_4.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 4#usize)
    (hl : ∀ k : Fin 4, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp)))[i])
    (hr : ∀ k : Fin 4, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_4 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 4,
          toField (toVector (lhs.val[k.val]'(by simp)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot4.packed packedValid hI lhs rhs hl hr)

theorem dot_product_5.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 5#usize)
    (hl : ∀ k : Fin 5, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp)))[i])
    (hr : ∀ k : Fin 5, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_5 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 5,
          toField (toVector (lhs.val[k.val]'(by simp)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot5.packed packedValid hI lhs rhs hl hr)

theorem dot_product_6.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 6#usize)
    (hl : ∀ k : Fin 6, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp)))[i])
    (hr : ∀ k : Fin 6, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_6 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 6,
          toField (toVector (lhs.val[k.val]'(by simp)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot6.packed packedValid hI lhs rhs hl hr)

theorem dot_product_7.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 7#usize)
    (hl : ∀ k : Fin 7, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp)))[i])
    (hr : ∀ k : Fin 7, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_7 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 7,
          toField (toVector (lhs.val[k.val]'(by simp)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot7.packed packedValid hI lhs rhs hl hr)

theorem dot_product_8.toField
    (iI : p3_monty_31_avx2.x86_64_avx2.packing.IntoM256 PackedKoalaBearAVX2
      p3_koala_bear.koala_bear.KoalaBearParameters)
    (hI : IsPackedInto iI KoalaBearPackedParams) (lhs rhs : Std.Array PackedKoalaBearAVX2 8#usize)
    (hl : ∀ k : Fin 8, ∀ i : Fin 8, Canonical (toVector (lhs.val[k.val]'(by simp)))[i])
    (hr : ∀ k : Fin 8, ∀ i : Fin 8, Canonical (toVector (rhs.val[k.val]'(by simp)))[i]) :
    p3_monty_31_avx2.x86_64_avx2.packing.dot_product_8 KoalaBearPackedParams iI iI lhs rhs
      ⦃ v => FromVectorSafe KoalaBear.fieldSize v ∧ ∀ i : Fin 8,
        toField ⟨lane v i, ()⟩ = ∑ k : Fin 8,
          toField (toVector (lhs.val[k.val]'(by simp)))[i] *
            toField (toVector (rhs.val[k.val]'(by simp)))[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx2.dot_toField Packed.prime_val Packed.two_pow_32_inv lhs rhs
    (_root_.Plonky3Lean.Proofs.Avx2.dot8.packed packedValid hI lhs rhs hl hr)

/-! ## `from_vector`'s safety condition -/

theorem add.from_vector_arg (x y : PackedKoalaBearAVX2)
    (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithAddPackedMontyField31AVX2PackedMontyField31AVX2.add KoalaBearPackedParams x y =
        p3_monty_31_avx2.x86_64_avx2.packing.PackedMontyField31AVX2.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx2.add.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem sub.from_vector_arg (x y : PackedKoalaBearAVX2)
    (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithSubPackedMontyField31AVX2PackedMontyField31AVX2.sub KoalaBearPackedParams x y =
        p3_monty_31_avx2.x86_64_avx2.packing.PackedMontyField31AVX2.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx2.sub.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem mul.from_vector_arg (x y : PackedKoalaBearAVX2)
    (hx : ∀ i : Fin 8, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 8, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithMulPackedMontyField31AVX2PackedMontyField31AVX2.mul KoalaBearPackedParams x y =
        p3_monty_31_avx2.x86_64_avx2.packing.PackedMontyField31AVX2.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx2.mul.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem neg.from_vector_arg (x : PackedKoalaBearAVX2)
    (hx : ∀ i : Fin 8, Canonical (toVector x)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithNegPackedMontyField31AVX2.neg KoalaBearPackedParams x =
        p3_monty_31_avx2.x86_64_avx2.packing.PackedMontyField31AVX2.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx2.neg.from_vector_arg packedValid x hx
  ⟨v, hs, he⟩

end Plonky3Lean.Proofs.P3KoalaBear.Avx2
