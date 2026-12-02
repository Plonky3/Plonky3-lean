module

public import Plonky3Lean.Proofs.Field.Monty31.Arith
public import Plonky3Lean.Proofs.Field.Monty31.Reduce
public import Plonky3Lean.Lib.Range
public import Plonky3Lean.Lib.Slice

@[expose] public section

/-!
# Monty31: `sum_array`, for any valid parameters

`sum_array::<N>` adds its inputs pairwise for `N <= 7`.

For `N >= 8` it adds the stored values in a `u64` and reduces once modulo `p`.
That arm is extracted from `hax_reshaped::sum_slice`, the body pre-patch `monty-31/050` gives it.

The `u64` cannot overflow for canonical inputs and `N <= 2^33`.
-/

open Aeneas Aeneas.Std CoreModels
open p3_monty_31
open Plonky3Lean.Spec.Monty31 Plonky3Lean.Lib

namespace Plonky3Lean.Proofs.Monty31

variable {MP : Type} {inst : data_traits.MontyParameters MP} {p mu : Std.U32}

/-- The sum of the stored values of the first `n` elements. -/
def sumNat (xs : List (Element MP)) (n : ℕ) : ℕ := ((xs.take n).map (fun x => x.value.val)).sum

theorem sumNat_succ (xs : List (Element MP)) (n : ℕ) (hn : n < xs.length) :
    sumNat xs (n + 1) = sumNat xs n + (xs[n]'hn).value.val := by
  unfold sumNat
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.sum_append]
  simp

theorem sumNat_mono (xs : List (Element MP)) {m n : ℕ} (h : m ≤ n) : sumNat xs m ≤ sumNat xs n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · refine le_trans (ih (by omega)) ?_
      rcases Nat.lt_or_ge n xs.length with h2 | h2
      · rw [sumNat_succ xs n h2]; omega
      · simp [sumNat, List.take_of_length_le h2, List.take_of_length_le (show xs.length ≤ n + 1 by omega)]
    · rw [show m = n + 1 by omega]

/-- Canonical elements sum below `n · p`. -/
theorem sumNat_le {P : ℕ} (xs : List (Element MP)) (hx : ∀ x ∈ xs, Canonical P x) (n : ℕ) :
    sumNat xs n ≤ n * P := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rcases Nat.lt_or_ge n xs.length with h2 | h2
    · rw [sumNat_succ xs n h2]
      have := hx _ (List.getElem_mem h2)
      unfold Canonical at this
      rw [Nat.add_mul]; omega
    · have : sumNat xs (n + 1) = sumNat xs n := by
        simp [sumNat, List.take_of_length_le h2, List.take_of_length_le (show xs.length ≤ n + 1 by omega)]
      rw [this, Nat.add_mul]; omega

/-- One turn of the loop of `sum_slice`. -/
theorem hax_reshaped.sum_slice_loop.body.spec (input : Slice (Element MP)) (K i : Std.Usize)
    (sum : Std.U64) (hK : K.val = input.val.length) (hi : i.val ≤ K.val)
    (hs : sum.val = sumNat input.val i.val) (hb : sumNat input.val K.val < 2 ^ 64) :
    hax_reshaped.sum_slice_loop.body input { start := i, «end» := K } sum ⦃ r => match r with
      | .done s => s.val = sumNat input.val K.val
      | .cont (it, s) => ∃ i' : Std.Usize, it = { start := i', «end» := K } ∧
          i'.val = i.val + 1 ∧ i'.val ≤ K.val ∧ s.val = sumNat input.val i'.val ⦄ := by
  unfold hax_reshaped.sum_slice_loop.body
  simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next]
  rcases Nat.lt_or_ge i.val K.val with h | h
  · obtain ⟨i', e, hi'⟩ := range_next_some i K h
    rw [e]
    simp only [bind_ok]
    have hlt : i.val < input.val.length := by omega
    have hm := sumNat_mono input.val (show i.val + 1 ≤ K.val by omega)
    rw [sumNat_succ input.val i.val hlt] at hm
    step*
    refine ⟨i', rfl, hi', by omega, ?_⟩
    rw [sum1_post, hi', sumNat_succ _ _ hlt, hs, i1_post, cast_u32_u64_val, mf_post1]
  · rw [range_next_none i K h]
    simp only [bind_ok]
    exact (WP.spec_ok _).mpr (by show sum.val = _; rw [hs, show i.val = K.val by omega])

/-- The loop of `sum_slice`, from index `i` with the sum of the elements before it. -/
theorem hax_reshaped.sum_slice_loop.spec (input : Slice (Element MP)) (K i : Std.Usize)
    (sum : Std.U64) (hK : K.val = input.val.length) (hi : i.val ≤ K.val)
    (hs : sum.val = sumNat input.val i.val) (hb : sumNat input.val K.val < 2 ^ 64) :
    hax_reshaped.sum_slice_loop { start := i, «end» := K } input sum
      ⦃ r => r.val = sumNat input.val K.val ⦄ := by
  unfold hax_reshaped.sum_slice_loop
  refine loop.spec_decr_nat (fun s => K.val - s.1.start.val)
    (fun s => s.1.«end» = K ∧ s.1.start.val ≤ K.val ∧ s.2.val = sumNat input.val s.1.start.val)
    _ _ _ ?_ ⟨rfl, hi, hs⟩
  rintro ⟨⟨i0, K0⟩, s0⟩ ⟨hK0, hi0, hs0⟩
  simp only at hK0 hi0 hs0
  subst hK0
  refine WP.spec_mono (hax_reshaped.sum_slice_loop.body.spec input K0 i0 s0 hK hi0 hs0 hb) ?_
  rintro (⟨it, s⟩ | s) h
  · obtain ⟨i', rfl, h1, h2, h3⟩ := h
    exact ⟨⟨rfl, h2, h3⟩, by simp only; omega⟩
  · exact h

theorem sumNat_length (xs : List (Element MP)) :
    sumNat xs xs.length = (xs.map (fun x => x.value.val)).sum := by
  simp [sumNat]

/-- The stored values of a list, added and decoded, are the sum of the decoded elements. -/
theorem sumNat_toField {P : ℕ} (xs : List (Element MP)) :
    ((sumNat xs xs.length : ℕ) : ZMod P) * (2 ^ 32 : ZMod P)⁻¹ = (xs.map (toField P)).sum := by
  rw [sumNat_length]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, ih]
    rfl

/-- `sum_slice` on canonical elements, at most `2^33` of them, is canonical and stands for their
sum. The `u64` holds the sum of the stored values, which is below `2^33 · p < 2^64`. -/
theorem hax_reshaped.sum_slice.toField (hv : Valid inst p mu) {P : ℕ} (hP : p.val = P)
    (input : Slice (Element MP)) (hc : ∀ x ∈ input.val, Canonical P x)
    (hlen : input.val.length ≤ 2 ^ 33) :
    hax_reshaped.sum_slice inst input
      ⦃ c => Canonical P c ∧ toField P c = (input.val.map (toField P)).sum ⦄ := by
  subst hP
  have hp := hv.lt
  have hp0 : 0 < p.val := by have := hv.odd; omega
  have hb : sumNat input.val input.val.length < 2 ^ 64 := by
    have h1 := sumNat_le input.val hc input.val.length
    have h2 : input.val.length * p.val ≤ 2 ^ 33 * p.val := Nat.mul_le_mul_right _ hlen
    omega
  unfold hax_reshaped.sum_slice
  rw [hv.prime]
  simp only [CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length, bind_ok]
  have hK : (Slice.len input).val = input.val.length := by simp
  refine WP.spec_bind (hax_reshaped.sum_slice_loop.spec input (Slice.len input) 0#usize 0#u64 hK
    (by simp) (by simp [sumNat]) (by rw [hK]; exact hb)) fun sum hsum => ?_
  rw [hK] at hsum
  step*
  have hval : c.value.val = sumNat input.val input.val.length % p.val := by
    have hlt : sum.val % p.val < p.val := Nat.mod_lt _ hp0
    have e4 : i4 = UScalar.cast .U32 i3 := by assumption
    rw [hsum] at hlt
    rw [i4_post, e4, cast_u64_u32_val, i3_post, i2_post, cast_u32_u64_val, hsum]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold Canonical; rw [hval]; exact Nat.mod_lt _ hp0, ?_⟩
  unfold Spec.Monty31.toField
  rw [hval, ZMod.natCast_mod, sumNat_toField]
  rfl

variable {FP : Type} {finst : data_traits.FieldParameters FP}

/-- What `sum_array` promises of its result `c` on the inputs `xs`. -/
def SumOf (P : ℕ) (xs : List (Element FP)) (c : Element FP) : Prop :=
  Canonical P c ∧ toField P c = (xs.map (toField P)).sum

/-- `sum_array::<N>` for `N <= 4`: the arms without a recursive call. -/
theorem sum_array_le_4 (hf : FieldValid finst p mu) {P : ℕ} (hP : p.val = P)
    (hz : finst.MONTY_ZERO ⦃ z => Canonical P z ∧ toField P z = 0 ⦄)
    (N : Std.Usize) (input : Slice (Element FP)) (hN : N.val = input.val.length)
    (hc : ∀ x ∈ input.val, Canonical P x) (h4 : N.val ≤ 4) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array N finst input
      ⦃ c => SumOf P input.val c ⦄ := by
  unfold monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array
  have hlen : N = Slice.len input := UScalar.eq_of_val_eq (by simpa using hN)
  simp only [CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
    bind_ok, massert, hlen, ite_true]
  have add := fun a b ha hb => monty_31.MontyField31.add.toField (P := P) hf.monty hP a b ha hb
  have hcan : ∀ (i : ℕ) (h : i < input.val.length), Canonical P (input.val[i]'h) :=
    fun i h => hc _ (List.getElem_mem h)
  have h4' : (Slice.len input).val ≤ 4 := by rw [← hlen]; exact h4
  have hl : input.val.length = (Slice.len input).val := by simp
  split
  · rename_i h
    simp only [Slice.len_val, Slice.length] at h
    unfold monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.ZERO
    refine WP.spec_mono hz fun z hz' => ⟨hz'.1, ?_⟩
    rw [hz'.2, List.length_eq_zero_iff.mp h]; rfl
  · rename_i h
    simp only [Slice.len_val, Slice.length] at h
    obtain ⟨a, hl⟩ := List.length_eq_one_iff.mp h
    step*
    subst_vars
    exact ⟨hcan _ _, by simp [hl]⟩
  · rename_i h
    simp only [Slice.len_val, Slice.length] at h
    obtain ⟨a, b, hl⟩ := List.length_eq_two.mp h
    step*
    subst_vars
    exact ⟨by assumption, by simp [*]⟩
  · rename_i h
    simp only [Slice.len_val, Slice.length] at h
    obtain ⟨a, b, c, hl⟩ := List.length_eq_three.mp h
    step*
    subst_vars
    exact ⟨by assumption, by simp [*]; ring⟩
  · rename_i h
    simp only [Slice.len_val, Slice.length] at h
    obtain ⟨a, b, c, d, hl⟩ : ∃ a b c d, input.val = [a, b, c, d] := by
      match hi : input.val, h with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    step*
    subst_vars
    exact ⟨by assumption, by simp [*]; ring⟩
  any_goals omega
  rename_i h0 h1 h2 h3 h4 _ _ _
  exact absurd (by omega : (Slice.len input).val = 0 ∨ (Slice.len input).val = 1 ∨
    (Slice.len input).val = 2 ∨ (Slice.len input).val = 3 ∨ (Slice.len input).val = 4)
    (by rintro (h | h | h | h | h) <;> [exact h0 h; exact h1 h; exact h2 h; exact h3 h; exact h4 h])

/-- A slice's first `k` elements and the rest add up to the whole. -/
theorem sum_split {P : ℕ} (xs : List (Element FP)) (k : ℕ) :
    ((xs.slice 0 k).map (toField P)).sum + ((xs.slice k xs.length).map (toField P)).sum =
      (xs.map (toField P)).sum := by
  simp only [List.slice, Nat.sub_zero, List.drop_zero]
  rw [List.take_of_length_le (l := xs.drop k) (by simp), ← List.sum_append, ← List.map_append,
    List.take_append_drop]

theorem mem_of_mem_slice {α : Type} {x : α} {xs : List α} {i j : ℕ} (h : x ∈ xs.slice i j) :
    x ∈ xs := by
  simp only [List.slice] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- `sum_array::<N>` on canonical inputs is canonical and stands for their sum.

It panics unless `N` is the number of inputs. For `N >= 8` the stored values are added in a `u64`,
which holds them for `N <= 2^33`. -/
theorem monty_31.MontyField31.sum_array.toField (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) (hz : finst.MONTY_ZERO ⦃ z => Canonical P z ∧ toField P z = 0 ⦄)
    (N : Std.Usize) (input : Slice (Element FP)) (hN : N.val = input.val.length)
    (hc : ∀ x ∈ input.val, Canonical P x) (h33 : N.val ≤ 2 ^ 33) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array N finst input
      ⦃ c => Canonical P c ∧ toField P c = (input.val.map (toField P)).sum ⦄ := by
  rcases Nat.lt_or_ge N.val 5 with h5 | h5
  · exact sum_array_le_4 hf hP hz N input hN hc (by omega)
  unfold monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.sum_array
  have hlen : N = Slice.len input := UScalar.eq_of_val_eq (by simpa using hN)
  simp only [CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
    bind_ok, massert, hlen, ite_true]
  have add := fun a b ha hb => monty_31.MontyField31.add.toField (P := P) hf.monty hP a b ha hb
  have h5' : 5 ≤ (Slice.len input).val := by rw [← hlen]; exact h5
  have hl : input.val.length = (Slice.len input).val := by simp
  split
  any_goals omega
  · rename_i h
    rw [index_rangeTo_eq input 4#usize (by simp only [Slice.len_val, Slice.length] at h ⊢; scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 4#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf hmf => ?_
    rw [slice_index_rangeFrom_eq input 4#usize (by scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 1#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf1 hmf1 => ?_
    refine WP.spec_mono (add mf mf1 hmf.1 hmf1.1) fun c hc' => ⟨hc'.1, ?_⟩
    rw [hc'.2, hmf.2, hmf1.2, Slice.from_val, Slice.from_val]
    exact sum_split input.val 4
  · rename_i h
    rw [index_rangeTo_eq input 4#usize (by simp only [Slice.len_val, Slice.length] at h ⊢; scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 4#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf hmf => ?_
    rw [slice_index_rangeFrom_eq input 4#usize (by scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 2#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf1 hmf1 => ?_
    refine WP.spec_mono (add mf mf1 hmf.1 hmf1.1) fun c hc' => ⟨hc'.1, ?_⟩
    rw [hc'.2, hmf.2, hmf1.2, Slice.from_val, Slice.from_val]
    exact sum_split input.val 4
  · rename_i h
    rw [index_rangeTo_eq input 4#usize (by simp only [Slice.len_val, Slice.length] at h ⊢; scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 4#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf hmf => ?_
    rw [slice_index_rangeFrom_eq input 4#usize (by scalar_tac)]
    simp only [bind_ok]
    refine WP.spec_bind (sum_array_le_4 hf hP hz 3#usize _
      (by simp [List.slice]; scalar_tac) (fun x hx => hc x (mem_of_mem_slice (by rwa [Slice.from_val] at hx))) (by decide))
      fun mf1 hmf1 => ?_
    refine WP.spec_mono (add mf mf1 hmf.1 hmf1.1) fun c hc' => ⟨hc'.1, ?_⟩
    rw [hc'.2, hmf.2, hmf1.2, Slice.from_val, Slice.from_val]
    exact sum_split input.val 4
  · exact hax_reshaped.sum_slice.toField hf.monty hP input hc (by omega)

end Plonky3Lean.Proofs.Monty31
