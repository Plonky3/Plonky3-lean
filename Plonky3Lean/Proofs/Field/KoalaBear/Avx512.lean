module

public import Plonky3Lean.Proofs.Field.Avx512.ToField
public import Plonky3Lean.Proofs.Field.KoalaBear.Packed

@[expose] public section

/-!
# KoalaBear: the AVX-512 packed arithmetic, at KoalaBear's parameters

The generic results of `Plonky3Lean.Proofs.Avx512`, at the dictionaries the koala-bear variant
(`P3KoalaBearAvx512`) extracts for `KoalaBearParameters`: the variant's `MontyParameters`
dictionary is P3KoalaBear's `MontyParams` (`KoalaBearMontyParamsAvx512.toPortable`, the bridge),
and `PACKED_P` and `PACKED_MU` hold `PRIME` and `MONTY_MU` in every lane (`packedValid`).

Lane `i` of each packed result is the portable scalar operator on lane `i` of the inputs, and so
stands for the field operation on lane `i`, in CompPoly's `KoalaBear.Field`.
-/

open Aeneas Aeneas.Std CoreModels
open Plonky3Lean.Lib Plonky3Lean.Spec.Packed.Avx512
open Plonky3Lean.Spec.KoalaBear (MontyParams FieldParams Element Canonical toField)

namespace Plonky3Lean.Proofs.P3KoalaBear.Avx512

/-- The bridge: the variant's `MontyParameters` dictionary for `KoalaBearParameters`, read as
P3Monty31's record, is P3KoalaBear's `MontyParams`. The constants are bound to P3KoalaBear's,
the derived impls are P3KoalaBear's, and `MONTY_MASK` is the trait default in both. -/
theorem KoalaBearMontyParamsAvx512.toPortable :
    toPortable KoalaBearMontyParamsAvx512 = MontyParams := by
  unfold Spec.Packed.Avx512.toPortable KoalaBearMontyParamsAvx512 MontyParams
  rw [p3_koala_bear_avx512.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters,
    p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters]
  rfl

theorem lanes_of_repeat (x : Std.U32) (d : M512i) (hdx : ∀ y ∈ d.val, y = x) (i : Fin 16) :
    lane d i = x := by
  have hi : i.val < d.val.length := by rw [Avx512.V.len]; exact i.isLt
  simp only [lane, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hdx _ (List.getElem_mem hi)

/-- KoalaBear's AVX-512 parameters are valid: `PACKED_P` and `PACKED_MU` are `PRIME` and `MONTY_MU`
in every lane. -/
theorem packedValid : Valid KoalaBearPackedParams 2130706433#u32 2164260865#u32 where
  monty := by
    show Spec.Monty31.Valid (toPortable KoalaBearMontyParamsAvx512) _ _
    rw [KoalaBearMontyParamsAvx512.toPortable]; exact Packed.valid
  packed_p := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 16#usize core.U32.Insts.CoreCloneClone (fun _ => rfl)
      2130706433#u32
    refine ⟨d, ?_, lanes_of_repeat _ d hdx⟩
    show p3_koala_bear_avx512.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx512PackingMontyParametersAVX512.PACKED_P = _
    unfold p3_koala_bear_avx512.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx512PackingMontyParametersAVX512.PACKED_P
    rw [hd, bind_ok]; rfl
  packed_mu := by
    obtain ⟨d, hd, hdx⟩ := array_repeat_eq 16#usize core.U32.Insts.CoreCloneClone (fun _ => rfl)
      2164260865#u32
    refine ⟨d, ?_, lanes_of_repeat _ d hdx⟩
    show p3_koala_bear_avx512.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx512PackingMontyParametersAVX512.PACKED_MU = _
    unfold p3_koala_bear_avx512.koala_bear.KoalaBearParameters.Insts.P3_monty_31X86_64_avx512PackingMontyParametersAVX512.PACKED_MU
    rw [hd, bind_ok]; rfl

/-! ## Lane `i` is the scalar operator on lane `i` -/

open p3_monty_31_avx512.x86_64_avx512.packing.PackedMontyField31AVX512.Insts

theorem add.lanewise (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31AVX512PackedMontyField31AVX512.add KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 16, Canonical (toVector z)[i]) ∧ ∀ i : Fin 16,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithAddMontyField31MontyField31.add
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx512.add.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx512.toPortable] at h
  exact h

theorem sub.lanewise (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31AVX512PackedMontyField31AVX512.sub KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 16, Canonical (toVector z)[i]) ∧ ∀ i : Fin 16,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithSubMontyField31MontyField31.sub
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx512.sub.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx512.toPortable] at h
  exact h

theorem mul.lanewise (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31AVX512PackedMontyField31AVX512.mul KoalaBearPackedParams x y
      ⦃ z => (∀ i : Fin 16, Canonical (toVector z)[i]) ∧ ∀ i : Fin 16,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithMulMontyField31MontyField31.mul
          MontyParams (toVector x)[i] (toVector y)[i] = .ok (toVector z)[i] ⦄ := by
  have h := _root_.Plonky3Lean.Proofs.Avx512.mul.lanewise packedValid x y hx hy
  rw [KoalaBearMontyParamsAvx512.toPortable] at h
  exact h

theorem neg.lanewise (x : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31AVX512.neg KoalaBearPackedParams x
      ⦃ z => (∀ i : Fin 16, Canonical (toVector z)[i]) ∧ ∀ i : Fin 16,
        p3_monty_31.monty_31.MontyField31.Insts.CoreOpsArithNegMontyField31.neg
          FieldParams (toVector x)[i] = .ok (toVector z)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.neg.lanewise packedValid FieldParams Packed.fieldValid Packed.monty_zero x hx

/-- `halve_avx512(v)`, the vector `PackedMontyField31AVX512::halve` passes to `from_vector`, for `v`
with canonical lanes: its lanes are canonical, and lane `i` is the scalar `halve` of lane `i`. -/
theorem halve_avx512.lanewise (v : M512i) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_avx512.x86_64_avx512.utils.halve_avx512 KoalaBearMontyParamsAvx512 v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 16,
        p3_monty_31.monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.halve
          FieldParams ⟨lane v i, ()⟩ = .ok ⟨lane r i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.halve_avx512.lanewise KoalaBearMontyParamsAvx512
    (by rw [KoalaBearMontyParamsAvx512.toPortable]; exact Packed.valid) (by decide) FieldParams Packed.fieldValid v hv

/-! ## As field elements -/

theorem add.toField (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithAddPackedMontyField31AVX512PackedMontyField31AVX512.add KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 16, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] + toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.add.toField packedValid Packed.prime_val x y hx hy

theorem sub.toField (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithSubPackedMontyField31AVX512PackedMontyField31AVX512.sub KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 16, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] - toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.sub.toField packedValid Packed.prime_val x y hx hy

theorem mul.toField (x y : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    CoreOpsArithMulPackedMontyField31AVX512PackedMontyField31AVX512.mul KoalaBearPackedParams x y
      ⦃ z => ∀ i : Fin 16, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = toField (toVector x)[i] * toField (toVector y)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.mul.toField packedValid Packed.prime_val x y hx hy

theorem neg.toField (x : PackedKoalaBearAVX512) (hx : ∀ i : Fin 16, Canonical (toVector x)[i]) :
    CoreOpsArithNegPackedMontyField31AVX512.neg KoalaBearPackedParams x
      ⦃ z => ∀ i : Fin 16, Canonical (toVector z)[i] ∧
        toField (toVector z)[i] = -toField (toVector x)[i] ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.neg.toField packedValid Packed.prime_val FieldParams Packed.fieldValid Packed.monty_zero x hx

theorem halve_avx512.toField (v : M512i) (hv : FromVectorSafe KoalaBear.fieldSize v) :
    p3_monty_31_avx512.x86_64_avx512.utils.halve_avx512 KoalaBearMontyParamsAvx512 v
      ⦃ r => FromVectorSafe KoalaBear.fieldSize r ∧ ∀ i : Fin 16,
        toField ⟨lane r i, ()⟩ * 2 = toField ⟨lane v i, ()⟩ ⦄ :=
  _root_.Plonky3Lean.Proofs.Avx512.halve_avx512.toField KoalaBearMontyParamsAvx512
    (by rw [KoalaBearMontyParamsAvx512.toPortable]; exact Packed.valid) (by decide) Packed.prime_val FieldParams Packed.fieldValid v hv

/-! ## `from_vector`'s safety condition -/

theorem add.from_vector_arg (x y : PackedKoalaBearAVX512)
    (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithAddPackedMontyField31AVX512PackedMontyField31AVX512.add KoalaBearPackedParams x y =
        p3_monty_31_avx512.x86_64_avx512.packing.PackedMontyField31AVX512.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx512.add.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem sub.from_vector_arg (x y : PackedKoalaBearAVX512)
    (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithSubPackedMontyField31AVX512PackedMontyField31AVX512.sub KoalaBearPackedParams x y =
        p3_monty_31_avx512.x86_64_avx512.packing.PackedMontyField31AVX512.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx512.sub.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem mul.from_vector_arg (x y : PackedKoalaBearAVX512)
    (hx : ∀ i : Fin 16, Canonical (toVector x)[i])
    (hy : ∀ i : Fin 16, Canonical (toVector y)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithMulPackedMontyField31AVX512PackedMontyField31AVX512.mul KoalaBearPackedParams x y =
        p3_monty_31_avx512.x86_64_avx512.packing.PackedMontyField31AVX512.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx512.mul.from_vector_arg packedValid x y hx hy
  ⟨v, hs, he⟩

theorem neg.from_vector_arg (x : PackedKoalaBearAVX512)
    (hx : ∀ i : Fin 16, Canonical (toVector x)[i]) :
    ∃ v, FromVectorSafe KoalaBear.fieldSize v ∧
      CoreOpsArithNegPackedMontyField31AVX512.neg KoalaBearPackedParams x =
        p3_monty_31_avx512.x86_64_avx512.packing.PackedMontyField31AVX512.from_vector
          KoalaBearPackedParams v :=
  let ⟨v, hs, _, he⟩ := _root_.Plonky3Lean.Proofs.Avx512.neg.from_vector_arg packedValid x hx
  ⟨v, hs, he⟩

end Plonky3Lean.Proofs.P3KoalaBear.Avx512
