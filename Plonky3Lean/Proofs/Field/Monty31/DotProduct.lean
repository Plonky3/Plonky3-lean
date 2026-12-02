module

public import Plonky3Lean.Proofs.Field.Monty31.Sum
public import Plonky3Lean.Lib.Scalar.Signed
public import Plonky3Lean.Lib.Scalar.U64

@[expose] public section

/-!
# Monty31: `dot_product`, for any valid parameters

`dot_product::<N>` has an arm for each `N <= 8`, which adds the `u64` products of the stored values
and reduces once, with `monty_reduce` or `large_monty_reduce`.

For `N >= 9` it adds the products of each run of four in a `u64`, the runs in a `u128`, and reduces
once with `monty_reduce_u128`.
That arm is extracted from `hax_reshaped::dot_product_chunked`, the body pre-patch `monty-31/060`
gives it.

`monty_reduce_u128` is correct only for `p >= 2^30` (see `Reduce`), so the arm for `N >= 9` is too.
-/

open Aeneas Aeneas.Std CoreModels
open p3_monty_31
open Plonky3Lean.Spec.Monty31 Plonky3Lean.Lib

namespace Plonky3Lean.Proofs.Monty31

variable {MP : Type} {inst : data_traits.MontyParameters MP} {p mu : Std.U32}

/-- The product of the stored values at index `j`. -/
def prodAt (lhs rhs : List (Element MP)) (j : ℕ) : ℕ :=
  (lhs.getD j ⟨0#u32, ()⟩).value.val * (rhs.getD j ⟨0#u32, ()⟩).value.val

/-- The sum of the first `n` products of stored values. -/
def dotNat (lhs rhs : List (Element MP)) (n : ℕ) : ℕ := ((List.range n).map (prodAt lhs rhs)).sum

theorem dotNat_succ (lhs rhs : List (Element MP)) (n : ℕ) :
    dotNat lhs rhs (n + 1) = dotNat lhs rhs n + prodAt lhs rhs n := by
  simp [dotNat, List.range_succ]

theorem dotNat_mono (lhs rhs : List (Element MP)) {m n : ℕ} (h : m ≤ n) :
    dotNat lhs rhs m ≤ dotNat lhs rhs n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h1 | h1
    · rw [dotNat_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show m = n + 1 by omega]

/-- A product of two canonical stored values, for `p < 2^31`. -/
theorem prodAt_le {P : ℕ} (hP : P < 2 ^ 31) (lhs rhs : List (Element MP))
    (hl : ∀ x ∈ lhs, Canonical P x) (hr : ∀ x ∈ rhs, Canonical P x) (j : ℕ) :
    prodAt lhs rhs j ≤ (P - 1) * (P - 1) := by
  have h1 : (lhs.getD j ⟨0#u32, ()⟩).value.val ≤ P - 1 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : lhs[j]? with
    | none => simp
    | some x => have := hl x (List.mem_of_getElem? h); unfold Canonical at this; simp; omega
  have h2 : (rhs.getD j ⟨0#u32, ()⟩).value.val ≤ P - 1 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : rhs[j]? with
    | none => simp
    | some x => have := hr x (List.mem_of_getElem? h); unfold Canonical at this; simp; omega
  exact Nat.mul_le_mul h1 h2

theorem dotNat_le {P : ℕ} (hP : P < 2 ^ 31) (lhs rhs : List (Element MP))
    (hl : ∀ x ∈ lhs, Canonical P x) (hr : ∀ x ∈ rhs, Canonical P x) (m n : ℕ) :
    dotNat lhs rhs (m + n) ≤ dotNat lhs rhs m + n * ((P - 1) * (P - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, dotNat_succ, Nat.add_mul]
    have := prodAt_le hP lhs rhs hl hr (m + n)
    omega

theorem prodAt_eq (lhs rhs : List (Element MP)) (k : ℕ) (hk : k < lhs.length)
    (hk' : k < rhs.length) :
    prodAt lhs rhs k = (lhs[k]'hk).value.val * (rhs[k]'hk').value.val := by
  rw [prodAt, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']

theorem dotNat_succ_get (lhs rhs : List (Element MP)) (k : ℕ) (hk : k < lhs.length)
    (hk' : k < rhs.length) :
    dotNat lhs rhs (k + 1) = dotNat lhs rhs k + (lhs[k]'hk).value.val * (rhs[k]'hk').value.val := by
  rw [dotNat_succ, prodAt_eq _ _ k hk hk']

theorem dotNat_zero (lhs rhs : List (Element MP)) : dotNat lhs rhs 0 = 0 := by simp [dotNat]

/-- One turn of the inner loop of `dot_product_chunked`: one product into the `u64`. -/
theorem hax_reshaped.dot_product_chunked_loop0_loop0.body.spec
    (lhs rhs : Slice (Element MP)) (i0 E i : Std.Usize) (s : Std.U64)
    (hE : E.val ≤ lhs.val.length) (hE' : E.val ≤ rhs.val.length) (hi : i.val ≤ E.val)
    (hs : dotNat lhs.val rhs.val i.val = dotNat lhs.val rhs.val i0.val + s.val)
    (hb : dotNat lhs.val rhs.val E.val < dotNat lhs.val rhs.val i0.val + 2 ^ 64) :
    hax_reshaped.dot_product_chunked_loop0_loop0.body lhs rhs { start := i, «end» := E } s
      ⦃ r => match r with
        | .done s' => dotNat lhs.val rhs.val E.val = dotNat lhs.val rhs.val i0.val + s'.val
        | .cont (it, s') => ∃ i' : Std.Usize, it = { start := i', «end» := E } ∧
            i'.val = i.val + 1 ∧ i'.val ≤ E.val ∧
            dotNat lhs.val rhs.val i'.val = dotNat lhs.val rhs.val i0.val + s'.val ⦄ := by
  unfold hax_reshaped.dot_product_chunked_loop0_loop0.body
  simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next]
  rcases Nat.lt_or_ge i.val E.val with h | h
  · obtain ⟨i', e, hi'⟩ := range_next_some i E h
    rw [e]
    simp only [bind_ok]
    have hl1 : i.val < lhs.val.length := by omega
    have hl2 : i.val < rhs.val.length := by omega
    have hpe := prodAt_eq lhs.val rhs.val i.val hl1 hl2
    have hmono : dotNat lhs.val rhs.val (i.val + 1) ≤ dotNat lhs.val rhs.val E.val :=
      dotNat_mono _ _ (by omega)
    rw [dotNat_succ] at hmono
    step*
    refine ⟨i', rfl, hi', by omega, ?_⟩
    rw [hi', dotNat_succ, hs, u64_prod_sum1_post, i3_post, i1_post, i2_post, cast_u32_u64_val,
      cast_u32_u64_val, mf_post1, mf1_post1, hpe]
    omega
  · rw [range_next_none i E h]
    simp only [bind_ok]
    exact (WP.spec_ok _).mpr (by
      show dotNat lhs.val rhs.val E.val = _ + s.val
      rw [← hs, show i.val = E.val by omega])

/-- The inner loop of `dot_product_chunked`: the products at `i..E`, added to `s`. -/
theorem hax_reshaped.dot_product_chunked_loop0_loop0.spec
    (lhs rhs : Slice (Element MP)) (i0 E i : Std.Usize) (s : Std.U64)
    (hE : E.val ≤ lhs.val.length) (hE' : E.val ≤ rhs.val.length) (hi : i.val ≤ E.val)
    (hs : dotNat lhs.val rhs.val i.val = dotNat lhs.val rhs.val i0.val + s.val)
    (hb : dotNat lhs.val rhs.val E.val < dotNat lhs.val rhs.val i0.val + 2 ^ 64) :
    hax_reshaped.dot_product_chunked_loop0_loop0 { start := i, «end» := E } lhs rhs s
      ⦃ r => dotNat lhs.val rhs.val E.val = dotNat lhs.val rhs.val i0.val + r.val ⦄ := by
  unfold hax_reshaped.dot_product_chunked_loop0_loop0
  refine loop.spec_decr_nat (fun st => E.val - st.1.start.val)
    (fun st => st.1.«end» = E ∧ st.1.start.val ≤ E.val ∧
      dotNat lhs.val rhs.val st.1.start.val = dotNat lhs.val rhs.val i0.val + st.2.val)
    _ _ _ ?_ ⟨rfl, hi, hs⟩
  rintro ⟨⟨j, E0⟩, s0⟩ ⟨hE0, hj, hs0⟩
  simp only at hE0 hj hs0
  subst hE0
  refine WP.spec_mono (hax_reshaped.dot_product_chunked_loop0_loop0.body.spec lhs rhs i0 E0 j s0
    hE hE' hj hs0 hb) ?_
  rintro (⟨it, s'⟩ | s') h
  · obtain ⟨i', rfl, h1, h2, h3⟩ := h
    exact ⟨⟨rfl, h2, h3⟩, by simp only; omega⟩
  · exact h

/-- One turn of the outer loop of `dot_product_chunked`: one run of at most four products. -/
theorem hax_reshaped.dot_product_chunked_loop0.body.spec {P : ℕ} (hP : P < 2 ^ 31)
    (lhs rhs : Slice (Element MP)) (n : Std.Usize) (acc : Std.U128) (start : Std.Usize)
    (hn : n.val = lhs.val.length) (hn' : n.val = rhs.val.length)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hst : start.val ≤ n.val) (hacc : acc.val = dotNat lhs.val rhs.val start.val) :
    hax_reshaped.dot_product_chunked_loop0.body lhs rhs n acc start ⦃ r => match r with
      | .done a => a.val = dotNat lhs.val rhs.val n.val
      | .cont (a, st) => st.val ≤ n.val ∧ a.val = dotNat lhs.val rhs.val st.val ∧
          n.val - st.val < n.val - start.val ⦄ := by
  unfold hax_reshaped.dot_product_chunked_loop0.body
  have hle := fun m k => dotNat_le hP lhs.val rhs.val hl hr m k
  have hsq : (P - 1) * (P - 1) ≤ 2 ^ 62 - 2 ^ 32 + 1 := by
    have : P - 1 ≤ 2 ^ 31 - 1 := by omega
    calc (P - 1) * (P - 1) ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) := Nat.mul_le_mul this this
      _ = 2 ^ 62 - 2 ^ 32 + 1 := by norm_num
  have hn64 : n.val < 2 ^ 64 := by
    have := n.hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp [h] at this <;> omega
  split
  · rename_i hlt
    have hlt' : start.val < n.val := by scalar_tac
    step
    obtain ⟨e, he, he1, he2, he3⟩ : ∃ e : Std.Usize,
        (if i < 4#usize then RustM.ok n else start + 4#usize) = .ok e ∧
          start.val < e.val ∧ e.val ≤ n.val ∧ e.val ≤ start.val + 4 := by
      by_cases h4 : i < 4#usize
      · exact ⟨n, by simp [h4], hlt', le_rfl, by scalar_tac⟩
      · have h4' : 4 ≤ i.val := by scalar_tac
        have hmax : start.val + (4#usize : Std.Usize).val ≤ UScalar.max .Usize := by
          have := n.hBounds; scalar_tac
        obtain ⟨e, he, hev⟩ := spec_imp_exists (UScalar.add_bv_spec hmax)
        have hev' : e.val = start.val + 4 := hev.1
        exact ⟨e, by simp [h4, he], by omega, by omega, by omega⟩
    rw [he]
    simp only [bind_ok]
    have hb : dotNat lhs.val rhs.val e.val < dotNat lhs.val rhs.val start.val + 2 ^ 64 := by
      have h := hle start.val (e.val - start.val)
      rw [show start.val + (e.val - start.val) = e.val by omega] at h
      have : (e.val - start.val) * ((P - 1) * (P - 1)) ≤ 4 * (2 ^ 62 - 2 ^ 32 + 1) :=
        Nat.mul_le_mul (by omega) hsq
      omega
    refine WP.spec_bind (hax_reshaped.dot_product_chunked_loop0_loop0.spec lhs rhs start e start
      0#u64 (by omega) (by omega) (by omega) (by simp) hb) fun u hu => ?_
    have hbig : dotNat lhs.val rhs.val e.val < 2 ^ 128 := by
      have h := hle 0 e.val
      simp only [Nat.zero_add, dotNat, List.range_zero, List.map_nil, List.sum_nil] at h
      have : e.val * ((P - 1) * (P - 1)) ≤ 2 ^ 64 * (2 ^ 62 - 2 ^ 32 + 1) :=
        Nat.mul_le_mul (by omega) hsq
      simp only [dotNat]
      omega
    step*
    refine ⟨he2, ?_, by omega⟩
    rw [acc_u1281_post, i1_post, cast_u64_u128_val, hacc, hu]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [hacc, show start.val = n.val by scalar_tac]

/-- The outer loop of `dot_product_chunked`: every product, in a `u128`. -/
theorem hax_reshaped.dot_product_chunked_loop0.spec {P : ℕ} (hP : P < 2 ^ 31)
    (lhs rhs : Slice (Element MP)) (n : Std.Usize)
    (hn : n.val = lhs.val.length) (hn' : n.val = rhs.val.length)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x) :
    hax_reshaped.dot_product_chunked_loop0 lhs rhs n 0#u128 0#usize
      ⦃ a => a.val = dotNat lhs.val rhs.val n.val ⦄ := by
  unfold hax_reshaped.dot_product_chunked_loop0
  refine loop.spec_decr_nat (fun st => n.val - st.2.val)
    (fun st => st.2.val ≤ n.val ∧ st.1.val = dotNat lhs.val rhs.val st.2.val)
    _ _ _ ?_ ⟨by simp, by simp [dotNat]⟩
  rintro ⟨acc, start⟩ ⟨hst, hacc⟩
  refine WP.spec_mono (hax_reshaped.dot_product_chunked_loop0.body.spec hP lhs rhs n acc start
    hn hn' hl hr hst hacc) ?_
  rintro (⟨a, st⟩ | a) h
  · exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · exact h

/-- `dot_product_chunked` on canonical elements, at most `2^34` of them, for `p >= 2^30`:
the canonical `c` with `c · 2^32 ≡ Σ lhs[j] · rhs[j] (mod p)`, over the stored values. -/
theorem hax_reshaped.dot_product_chunked.spec (hv : Valid inst p mu) (hp30 : 2 ^ 30 ≤ p.val)
    (lhs rhs : Slice (Element MP)) (hlen : lhs.val.length = rhs.val.length)
    (hl : ∀ x ∈ lhs.val, Canonical p.val x) (hr : ∀ x ∈ rhs.val, Canonical p.val x)
    (hN : lhs.val.length ≤ 2 ^ 34) :
    hax_reshaped.dot_product_chunked inst lhs rhs ⦃ c => c.value.val < p.val ∧
      c.value.val * 2 ^ 32 % p.val = dotNat lhs.val rhs.val lhs.val.length % p.val ⦄ := by
  have hp := hv.lt
  unfold hax_reshaped.dot_product_chunked
  simp only [CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length, bind_ok]
  have hK : (Slice.len lhs).val = lhs.val.length := by simp
  refine WP.spec_bind (hax_reshaped.dot_product_chunked_loop0.spec hp lhs rhs (Slice.len lhs) hK
    (by rw [hK, hlen]) hl hr) fun acc hacc => ?_
  rw [hK] at hacc
  have h96 : acc.val < 2 ^ 96 := by
    have h := dotNat_le hp lhs.val rhs.val hl hr 0 lhs.val.length
    simp only [Nat.zero_add] at h
    have h0 : dotNat lhs.val rhs.val 0 = 0 := by simp [dotNat]
    have hsq : (p.val - 1) * (p.val - 1) ≤ 2 ^ 62 - 2 ^ 32 + 1 := by
      have : p.val - 1 ≤ 2 ^ 31 - 1 := by omega
      calc (p.val - 1) * (p.val - 1) ≤ (2 ^ 31 - 1) * (2 ^ 31 - 1) := Nat.mul_le_mul this this
        _ = 2 ^ 62 - 2 ^ 32 + 1 := by norm_num
    have : lhs.val.length * ((p.val - 1) * (p.val - 1)) ≤ 2 ^ 34 * (2 ^ 62 - 2 ^ 32 + 1) :=
      Nat.mul_le_mul hN hsq
    omega
  refine WP.spec_bind (utils.monty_reduce_u128.spec hv hp30 acc h96) fun r hr' => ?_
  refine WP.spec_mono (monty_31.MontyField31.new_monty.spec r) fun c hc => ?_
  rw [hc, ← hacc]
  exact hr'

/-- The correction the arms for `5 <= N <= 8` apply to a sum of four products: taking the smaller
of `h` and `h - 2^32 p` (wrapping) brings it under `2^32 p` and keeps its residue. -/
theorem corr_min {P h c m : ℕ} (hP : P < 2 ^ 31) (hh : h < 2 * 2 ^ 32 * P)
    (hc : c = (h + 2 ^ 64 - P * 2 ^ 32) % 2 ^ 64) (hm : m = min h c) :
    m < 2 ^ 32 * P ∧ (m = h ∨ h = m + P * 2 ^ 32) := by
  subst hc hm
  rw [Nat.min_def]
  split <;> omega

theorem corr_mod {P h m : ℕ} (hm : m = h ∨ h = m + P * 2 ^ 32) (t : ℕ) :
    (m + t) % P = (h + t) % P := by
  rcases hm with rfl | rfl
  · rfl
  · rw [show m + P * 2 ^ 32 + t = m + t + P * 2 ^ 32 by omega, Nat.add_mul_mod_self_left]

theorem corr_sum1 {P m t sq : ℕ} (hm : m < 2 ^ 32 * P) (ht : t ≤ 2 * sq)
    (hsq : 2 * sq < 2 ^ 32 * P) : m + t < 2 * 2 ^ 32 * P := by omega

theorem corr_sum2 {P m n : ℕ} (hm : m < 2 ^ 32 * P) (hn : n < 2 ^ 32 * P) :
    m + n < 2 * 2 ^ 32 * P := by omega

/-- The product of two widened `u32` fits in a `u64`. -/
theorem u32_mul_le (a b : Std.U32) :
    (UScalar.cast .U64 a).val * (UScalar.cast .U64 b).val ≤ UScalar.max .U64 := by
  rw [cast_u32_u64_val, cast_u32_u64_val]
  simp only [UScalar.max, UScalarTy.U64_numBits_eq]
  have ha := u32_lt a
  have hb := u32_lt b
  have : a.val * b.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

variable {FP : Type} {finst : data_traits.FieldParameters FP}

/-- The field dot product of the first `n` elements. -/
def dotField (P : ℕ) (lhs rhs : List (Element FP)) (n : ℕ) : ZMod P :=
  ((List.range n).map fun j =>
    toField P (lhs.getD j ⟨0#u32, ()⟩) * toField P (rhs.getD j ⟨0#u32, ()⟩)).sum

/-- Over two lists of length `n`, `dotField` is the sum of the products of paired elements. -/
theorem dotField_eq_zipWith (P : ℕ) (lhs rhs : List (Element FP)) (n : ℕ)
    (hl : lhs.length = n) (hr : rhs.length = n) :
    dotField P lhs rhs n = (List.zipWith (fun a b => toField P a * toField P b) lhs rhs).sum := by
  induction n generalizing lhs rhs with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    simp [dotField]
  | succ n ih =>
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨b, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    rw [List.zipWith_cons_cons, List.sum_cons,
      ← ih l r (by simpa using hl) (by simpa using hr)]
    simp [dotField, List.range_succ_eq_map, List.map_map, Function.comp_def]

/-- The products of the stored values, decoded twice, are the field dot product. -/
theorem dotNat_toField (P : ℕ) (lhs rhs : List (Element FP)) (n : ℕ) :
    ((dotNat lhs rhs n : ℕ) : ZMod P) * (2 ^ 32 : ZMod P)⁻¹ * (2 ^ 32 : ZMod P)⁻¹ =
      dotField P lhs rhs n := by
  induction n with
  | zero => simp [dotNat, dotField]
  | succ n ih =>
    rw [dotNat_succ, Nat.cast_add, add_mul, add_mul, ih]
    simp only [dotField, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, prodAt, Nat.cast_mul,
      Spec.Monty31.toField]
    ring

/-- A canonical `c` with `c · 2^32 ≡ Σ lhs[j] · rhs[j]` over the stored values stands for the
field dot product. -/
theorem toField_of_dotNat {P : ℕ} (hodd : P % 2 = 1) (lhs rhs : List (Element FP)) (n : ℕ)
    (c : Element FP) (h : c.value.val * 2 ^ 32 % P = dotNat lhs rhs n % P) :
    toField P c = dotField P lhs rhs n := by
  have h' : ((c.value.val * 2 ^ 32 : ℕ) : ZMod P) = ((dotNat lhs rhs n : ℕ) : ZMod P) := by
    rw [← ZMod.natCast_mod, h, ZMod.natCast_mod]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hu := ZMod.mul_inv_of_unit _ (two_pow_32_isUnit (P := P) hodd)
  rw [← dotNat_toField, ← h']
  unfold Spec.Monty31.toField
  rw [mul_assoc (c.value.val : ZMod P) (2 ^ 32), hu, mul_one]

set_option hygiene false in
/-- The start of every arm's proof: the two `const` assertions, and the bounds the arms share. -/
local macro "dot_prelude" : tactic => `(tactic| (
  subst hP
  have hv := hf.monty
  have hp := hv.lt
  have hodd := hv.odd
  have hp0 : 0 < p.val := by omega
  have hlen : lhs.val.length = N.val := lhs.property
  have hlen' : rhs.val.length = N.val := rhs.property
  have hpr := prodAt_le hp lhs.val rhs.val hl hr
  have hsq2 : 2 * ((p.val - 1) * (p.val - 1)) < 2 ^ 32 * p.val := by
    have : p.val - 1 < 2 ^ 31 := by omega
    nlinarith [Nat.sub_le p.val 1]
  have hsq4 : 4 * ((p.val - 1) * (p.val - 1)) < 2 * 2 ^ 32 * p.val := by omega
  have hp32 : p.val * 2 ^ 32 < 2 ^ 64 := by omega
  have hsq62 : (p.val - 1) * (p.val - 1) < 2 ^ 62 := by omega
  unfold monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product
  rw [hv.bits, hv.prime]
  step
  step
  have hi1 : i1.val = 2 ^ 34 := by rw [i1_post]; simp [U64.size, U64.numBits]
  have hc1 : i ≤ i1 := by
    rw [UScalar.le_equiv, hi1, i_post, UScalar.cast_val_eq]
    exact le_trans (Nat.mod_le _ _) hN
  simp only [massert, hc1, ite_true, bind_ok]
  step
  step
  have hi5 : i5.val = 2 ^ 31 := by rw [i5_post]; simp [U64.size, U64.numBits]
  have hc2 : i4 < i5 := by
    rw [UScalar.lt_equiv, hi5, i4_post, cast_u32_u64_val]; exact hp
  simp only [hc2, ite_true, bind_ok]
  have hgl : ∀ (k : ℕ) (h : k < lhs.val.length), (lhs.val[k]'h).value.val < p.val :=
    fun k h => hl _ (List.getElem_mem h)
  have hgr : ∀ (k : ℕ) (h : k < rhs.val.length), (rhs.val[k]'h).value.val < p.val :=
    fun k h => hr _ (List.getElem_mem h)))

/-- The arm of `dot_product::<N>` for `N = 0`. -/
theorem monty_31.MontyField31.dot_product.arm0 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P)
    (hz : finst.MONTY_ZERO ⦃ z => Canonical P z ∧ toField P z = 0 ⦄) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 0) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  unfold monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.ZERO
  refine WP.spec_mono hz fun z hz' => ⟨hz'.1, ?_⟩
  rw [hz'.2]; simp [dotField]

/-- The arm of `dot_product::<N>` for `N = 1`. -/
theorem monty_31.MontyField31.dot_product.arm1 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 1) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have dk : dotNat lhs.val rhs.val 1 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have fin : ∀ (n : ℕ) (c : Element FP), c.value.val < p.val →
      c.value.val * 2 ^ 32 % p.val = dotNat lhs.val rhs.val n % p.val →
      Canonical p.val c ∧ Spec.Monty31.toField p.val c = dotField p.val lhs.val rhs.val n :=
    fun n c h1 h2 => ⟨h1, toField_of_dotNat hodd _ _ _ c h2⟩
  step*

/-- The arm of `dot_product::<N>` for `N = 2`. -/
theorem monty_31.MontyField31.dot_product.arm2 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 2) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have dk : dotNat lhs.val rhs.val 2 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have fin : ∀ (n : ℕ) (c : Element FP), c.value.val < p.val →
      c.value.val * 2 ^ 32 % p.val = dotNat lhs.val rhs.val n % p.val →
      Canonical p.val c ∧ Spec.Monty31.toField p.val c = dotField p.val lhs.val rhs.val n :=
    fun n c h1 h2 => ⟨h1, toField_of_dotNat hodd _ _ _ c h2⟩
  step*

/-- The arm of `dot_product::<N>` for `N = 3`. -/
theorem monty_31.MontyField31.dot_product.arm3 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 3) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have dk : dotNat lhs.val rhs.val 3 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have fin : ∀ (n : ℕ) (c : Element FP), c.value.val < p.val →
      c.value.val * 2 ^ 32 % p.val = dotNat lhs.val rhs.val n % p.val →
      Canonical p.val c ∧ Spec.Monty31.toField p.val c = dotField p.val lhs.val rhs.val n :=
    fun n c h1 h2 => ⟨h1, toField_of_dotNat hodd _ _ _ c h2⟩
  step*

/-- The arm of `dot_product::<N>` for `N = 4`. -/
theorem monty_31.MontyField31.dot_product.arm4 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 4) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have q3 := hpr 3
  rw [prodAt_eq _ _ 3 (by omega) (by omega)] at q3
  have dk : dotNat lhs.val rhs.val 4 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 3 (by omega) (by omega),
      dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have fin : ∀ (n : ℕ) (c : Element FP), c.value.val < p.val →
      c.value.val * 2 ^ 32 % p.val = dotNat lhs.val rhs.val n % p.val →
      Canonical p.val c ∧ Spec.Monty31.toField p.val c = dotField p.val lhs.val rhs.val n :=
    fun n c h1 h2 => ⟨h1, toField_of_dotNat hodd _ _ _ c h2⟩
  step*

/-- The arm of `dot_product::<N>` for `N = 5`. -/
theorem monty_31.MontyField31.dot_product.arm5 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 5) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have q3 := hpr 3
  rw [prodAt_eq _ _ 3 (by omega) (by omega)] at q3
  have q4 := hpr 4
  rw [prodAt_eq _ _ 4 (by omega) (by omega)] at q4
  have dk : dotNat lhs.val rhs.val 5 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val +
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 4 (by omega) (by omega),
      dotNat_succ_get _ _ 3 (by omega) (by omega),
      dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have b_head :
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  have b_tail :
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val ≤ 2 * ((p.val - 1) * (p.val - 1)) := by
    omega
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i8 hh => ?_
  have i8_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i8_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i11 hh => ?_
  have i11_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i11_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i8) (y := i11) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i12 hh => ?_
  have i12_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i15 hh => ?_
  have i15_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i15_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i12) (y := i15) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i16 hh => ?_
  have i16_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i19 hh => ?_
  have i19_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i19_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i16) (y := i19) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun head_sum hh => ?_
  have head_sum_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun tail_sum hh => ?_
  have tail_sum_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at tail_sum_post
  step as ⟨i22, i22_post⟩
  step as ⟨i23, i23_post, _, _⟩
  step as ⟨head_sum_corr, head_sum_corr_post⟩
  step as ⟨i24, i24_post⟩
  have h_head_sum : head_sum.val =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val := by
    rw [head_sum_post, i16_post, i12_post, i8_post, i11_post, i15_post, i19_post]
  have h_tail_sum : tail_sum.val =
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val := by
    rw [tail_sum_post]
  have e0 : i23.val = p.val * 2 ^ 32 := by
    rw [i23_post, i22_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c0 := corr_min hp (h := head_sum.val) (by rw [h_head_sum]; exact b_head)
    (by rw [head_sum_corr_post, e0]) i24_post
  have hS : i24.val + tail_sum.val < 2 * 2 ^ 32 * p.val :=
    corr_sum1 c0.1 (by rw [h_tail_sum]; exact b_tail) hsq2
  have hM := corr_mod c0.2 tail_sum.val
  have hmax : i24.val + tail_sum.val ≤ U64.max := by
    have : 2 * 2 ^ 32 * p.val < 2 ^ 64 := by omega
    simp only [U64.max_eq]; omega
  step as ⟨s, hs⟩
  refine WP.spec_bind (utils.large_monty_reduce.spec hv s (by rw [hs]; exact hS)) fun r hr' => ?_
  refine WP.spec_mono (monty_31.MontyField31.new_monty.spec r) fun c hc => ?_
  refine ⟨by show c.value.val < p.val; rw [hc]; exact hr'.1, toField_of_dotNat hodd _ _ 5 c ?_⟩
  rw [hc, hr'.2, hs, hM, dk, h_head_sum, h_tail_sum]

/-- The arm of `dot_product::<N>` for `N = 6`. -/
theorem monty_31.MontyField31.dot_product.arm6 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 6) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have q3 := hpr 3
  rw [prodAt_eq _ _ 3 (by omega) (by omega)] at q3
  have q4 := hpr 4
  rw [prodAt_eq _ _ 4 (by omega) (by omega)] at q4
  have q5 := hpr 5
  rw [prodAt_eq _ _ 5 (by omega) (by omega)] at q5
  have dk : dotNat lhs.val rhs.val 6 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val +
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 5 (by omega) (by omega),
      dotNat_succ_get _ _ 4 (by omega) (by omega),
      dotNat_succ_get _ _ 3 (by omega) (by omega),
      dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have b_head :
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  have b_tail :
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val ≤ 2 * ((p.val - 1) * (p.val - 1)) := by
    omega
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i8 hh => ?_
  have i8_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i8_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i11 hh => ?_
  have i11_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i11_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i8) (y := i11) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i12 hh => ?_
  have i12_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i15 hh => ?_
  have i15_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i15_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i12) (y := i15) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i16 hh => ?_
  have i16_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i19 hh => ?_
  have i19_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i19_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i16) (y := i19) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun head_sum hh => ?_
  have head_sum_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i22 hh => ?_
  have i22_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i22_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i25 hh => ?_
  have i25_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i25_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i22) (y := i25) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun tail_sum hh => ?_
  have tail_sum_post := hh.1
  clear hh
  step as ⟨i26, i26_post⟩
  step as ⟨i27, i27_post, _, _⟩
  step as ⟨head_sum_corr, head_sum_corr_post⟩
  step as ⟨i28, i28_post⟩
  have h_head_sum : head_sum.val =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val := by
    rw [head_sum_post, i16_post, i12_post, i8_post, i11_post, i15_post, i19_post]
  have h_tail_sum : tail_sum.val =
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val := by
    rw [tail_sum_post, i22_post, i25_post]
  have e0 : i27.val = p.val * 2 ^ 32 := by
    rw [i27_post, i26_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c0 := corr_min hp (h := head_sum.val) (by rw [h_head_sum]; exact b_head)
    (by rw [head_sum_corr_post, e0]) i28_post
  have hS : i28.val + tail_sum.val < 2 * 2 ^ 32 * p.val :=
    corr_sum1 c0.1 (by rw [h_tail_sum]; exact b_tail) hsq2
  have hM := corr_mod c0.2 tail_sum.val
  have hmax : i28.val + tail_sum.val ≤ U64.max := by
    have : 2 * 2 ^ 32 * p.val < 2 ^ 64 := by omega
    simp only [U64.max_eq]; omega
  step as ⟨s, hs⟩
  refine WP.spec_bind (utils.large_monty_reduce.spec hv s (by rw [hs]; exact hS)) fun r hr' => ?_
  refine WP.spec_mono (monty_31.MontyField31.new_monty.spec r) fun c hc => ?_
  refine ⟨by show c.value.val < p.val; rw [hc]; exact hr'.1, toField_of_dotNat hodd _ _ 6 c ?_⟩
  rw [hc, hr'.2, hs, hM, dk, h_head_sum, h_tail_sum]
  simp only [Nat.add_assoc]

/-- The arm of `dot_product::<N>` for `N = 7`. -/
theorem monty_31.MontyField31.dot_product.arm7 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 7) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have q3 := hpr 3
  rw [prodAt_eq _ _ 3 (by omega) (by omega)] at q3
  have q4 := hpr 4
  rw [prodAt_eq _ _ 4 (by omega) (by omega)] at q4
  have q5 := hpr 5
  rw [prodAt_eq _ _ 5 (by omega) (by omega)] at q5
  have q6 := hpr 6
  rw [prodAt_eq _ _ 6 (by omega) (by omega)] at q6
  have dk : dotNat lhs.val rhs.val 7 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val +
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 6 (by omega) (by omega),
      dotNat_succ_get _ _ 5 (by omega) (by omega),
      dotNat_succ_get _ _ 4 (by omega) (by omega),
      dotNat_succ_get _ _ 3 (by omega) (by omega),
      dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have b_head :
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  have b_tail :
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i8 hh => ?_
  have i8_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i8_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i11 hh => ?_
  have i11_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i11_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i8) (y := i11) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i12 hh => ?_
  have i12_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i15 hh => ?_
  have i15_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i15_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i12) (y := i15) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i16 hh => ?_
  have i16_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i19 hh => ?_
  have i19_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i19_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i16) (y := i19) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun head_sum hh => ?_
  have head_sum_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i22 hh => ?_
  have i22_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i22_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i25 hh => ?_
  have i25_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i25_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i22) (y := i25) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i26 hh => ?_
  have i26_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i29 hh => ?_
  have i29_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i29_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i26) (y := i29) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun tail_sum hh => ?_
  have tail_sum_post := hh.1
  clear hh
  step as ⟨i30, i30_post⟩
  step as ⟨i31, i31_post, _, _⟩
  step as ⟨head_sum_corr, head_sum_corr_post⟩
  step as ⟨i32, i32_post⟩
  step as ⟨i33, i33_post, _, _⟩
  step as ⟨tail_sum_corr, tail_sum_corr_post⟩
  step as ⟨i34, i34_post⟩
  step as ⟨i35, i35_post⟩
  have h_head_sum : head_sum.val =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val := by
    rw [head_sum_post, i16_post, i12_post, i8_post, i11_post, i15_post, i19_post]
  have h_tail_sum : tail_sum.val =
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val := by
    rw [tail_sum_post, i26_post, i22_post, i25_post, i29_post]
  have e0 : i31.val = p.val * 2 ^ 32 := by
    rw [i31_post, i30_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c0 := corr_min hp (h := head_sum.val) (by rw [h_head_sum]; exact b_head)
    (by rw [head_sum_corr_post, e0]) i34_post
  have e1 : i33.val = p.val * 2 ^ 32 := by
    rw [i33_post, i32_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c1 := corr_min hp (h := tail_sum.val) (by rw [h_tail_sum]; exact b_tail)
    (by rw [tail_sum_corr_post, e1]) i35_post
  have hS : i34.val + i35.val < 2 * 2 ^ 32 * p.val := corr_sum2 c0.1 c1.1
  have hM : (i34.val + i35.val) % p.val = (head_sum.val + tail_sum.val) % p.val := by
    rw [corr_mod c0.2, Nat.add_comm head_sum.val, corr_mod c1.2, Nat.add_comm]
  have hmax : i34.val + i35.val ≤ U64.max := by
    have : 2 * 2 ^ 32 * p.val < 2 ^ 64 := by omega
    simp only [U64.max_eq]; omega
  step as ⟨s, hs⟩
  refine WP.spec_bind (utils.large_monty_reduce.spec hv s (by rw [hs]; exact hS)) fun r hr' => ?_
  refine WP.spec_mono (monty_31.MontyField31.new_monty.spec r) fun c hc => ?_
  refine ⟨by show c.value.val < p.val; rw [hc]; exact hr'.1, toField_of_dotNat hodd _ _ 7 c ?_⟩
  rw [hc, hr'.2, hs, hM, dk, h_head_sum, h_tail_sum]
  simp only [Nat.add_assoc]

/-- The arm of `dot_product::<N>` for `N = 8`. -/
theorem monty_31.MontyField31.dot_product.arm8 (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : N.val = 8) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have hN : N.val ≤ 2 ^ 34 := by omega
  dot_prelude
  rw [hk]
  have q0 := hpr 0
  rw [prodAt_eq _ _ 0 (by omega) (by omega)] at q0
  have q1 := hpr 1
  rw [prodAt_eq _ _ 1 (by omega) (by omega)] at q1
  have q2 := hpr 2
  rw [prodAt_eq _ _ 2 (by omega) (by omega)] at q2
  have q3 := hpr 3
  rw [prodAt_eq _ _ 3 (by omega) (by omega)] at q3
  have q4 := hpr 4
  rw [prodAt_eq _ _ 4 (by omega) (by omega)] at q4
  have q5 := hpr 5
  rw [prodAt_eq _ _ 5 (by omega) (by omega)] at q5
  have q6 := hpr 6
  rw [prodAt_eq _ _ 6 (by omega) (by omega)] at q6
  have q7 := hpr 7
  rw [prodAt_eq _ _ 7 (by omega) (by omega)] at q7
  have dk : dotNat lhs.val rhs.val 8 =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val +
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val +
      (lhs.val[7]'(by omega)).value.val * (rhs.val[7]'(by omega)).value.val := by
    rw [dotNat_succ_get _ _ 7 (by omega) (by omega),
      dotNat_succ_get _ _ 6 (by omega) (by omega),
      dotNat_succ_get _ _ 5 (by omega) (by omega),
      dotNat_succ_get _ _ 4 (by omega) (by omega),
      dotNat_succ_get _ _ 3 (by omega) (by omega),
      dotNat_succ_get _ _ 2 (by omega) (by omega),
      dotNat_succ_get _ _ 1 (by omega) (by omega),
      dotNat_succ_get _ _ 0 (by omega) (by omega),
      dotNat_zero, Nat.zero_add]
  have b_head :
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  have b_tail :
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val +
      (lhs.val[7]'(by omega)).value.val * (rhs.val[7]'(by omega)).value.val < 2 * 2 ^ 32 * p.val := by
    omega
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i8 hh => ?_
  have i8_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i8_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i11 hh => ?_
  have i11_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i11_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i8) (y := i11) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i12 hh => ?_
  have i12_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i15 hh => ?_
  have i15_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i15_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i12) (y := i15) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i16 hh => ?_
  have i16_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i19 hh => ?_
  have i19_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i19_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i16) (y := i19) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun head_sum hh => ?_
  have head_sum_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i22 hh => ?_
  have i22_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i22_post
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i25 hh => ?_
  have i25_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i25_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i22) (y := i25) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i26 hh => ?_
  have i26_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i29 hh => ?_
  have i29_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i29_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i26) (y := i29) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun i30 hh => ?_
  have i30_post := hh.1
  clear hh
  step as ⟨a, _, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, _, hb⟩
  step as ⟨y, hy⟩
  subst hx hy ha hb
  refine WP.spec_bind (UScalar.mul_bv_spec (u32_mul_le _ _)) fun i33 hh => ?_
  have i33_post := hh.1
  clear hh
  simp only [cast_u32_u64_val] at i33_post
  refine WP.spec_bind (UScalar.add_bv_spec (x := i30) (y := i33) (by
    simp only [UScalar.max, UScalarTy.U64_numBits_eq]; omega)) fun tail_sum hh => ?_
  have tail_sum_post := hh.1
  clear hh
  step as ⟨i34, i34_post⟩
  step as ⟨i35, i35_post, _, _⟩
  step as ⟨head_sum_corr, head_sum_corr_post⟩
  step as ⟨i36, i36_post⟩
  step as ⟨i37, i37_post, _, _⟩
  step as ⟨tail_sum_corr, tail_sum_corr_post⟩
  step as ⟨i38, i38_post⟩
  step as ⟨i39, i39_post⟩
  have h_head_sum : head_sum.val =
      (lhs.val[0]'(by omega)).value.val * (rhs.val[0]'(by omega)).value.val +
      (lhs.val[1]'(by omega)).value.val * (rhs.val[1]'(by omega)).value.val +
      (lhs.val[2]'(by omega)).value.val * (rhs.val[2]'(by omega)).value.val +
      (lhs.val[3]'(by omega)).value.val * (rhs.val[3]'(by omega)).value.val := by
    rw [head_sum_post, i16_post, i12_post, i8_post, i11_post, i15_post, i19_post]
  have h_tail_sum : tail_sum.val =
      (lhs.val[4]'(by omega)).value.val * (rhs.val[4]'(by omega)).value.val +
      (lhs.val[5]'(by omega)).value.val * (rhs.val[5]'(by omega)).value.val +
      (lhs.val[6]'(by omega)).value.val * (rhs.val[6]'(by omega)).value.val +
      (lhs.val[7]'(by omega)).value.val * (rhs.val[7]'(by omega)).value.val := by
    rw [tail_sum_post, i30_post, i26_post, i22_post, i25_post, i29_post, i33_post]
  have e0 : i35.val = p.val * 2 ^ 32 := by
    rw [i35_post, i34_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c0 := corr_min hp (h := head_sum.val) (by rw [h_head_sum]; exact b_head)
    (by rw [head_sum_corr_post, e0]) i38_post
  have e1 : i37.val = p.val * 2 ^ 32 := by
    rw [i37_post, i36_post, cast_u32_u64_val, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact hp32)
  have c1 := corr_min hp (h := tail_sum.val) (by rw [h_tail_sum]; exact b_tail)
    (by rw [tail_sum_corr_post, e1]) i39_post
  have hS : i38.val + i39.val < 2 * 2 ^ 32 * p.val := corr_sum2 c0.1 c1.1
  have hM : (i38.val + i39.val) % p.val = (head_sum.val + tail_sum.val) % p.val := by
    rw [corr_mod c0.2, Nat.add_comm head_sum.val, corr_mod c1.2, Nat.add_comm]
  have hmax : i38.val + i39.val ≤ U64.max := by
    have : 2 * 2 ^ 32 * p.val < 2 ^ 64 := by omega
    simp only [U64.max_eq]; omega
  step as ⟨s, hs⟩
  refine WP.spec_bind (utils.large_monty_reduce.spec hv s (by rw [hs]; exact hS)) fun r hr' => ?_
  refine WP.spec_mono (monty_31.MontyField31.new_monty.spec r) fun c hc => ?_
  refine ⟨by show c.value.val < p.val; rw [hc]; exact hr'.1, toField_of_dotNat hodd _ _ 8 c ?_⟩
  rw [hc, hr'.2, hs, hM, dk, h_head_sum, h_tail_sum]
  simp only [Nat.add_assoc]

/-- The arm of `dot_product::<N>` for `N >= 9`, which is `dot_product_chunked`. -/
theorem monty_31.MontyField31.dot_product.arm_chunked (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) (hp30 : 2 ^ 30 ≤ P) {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hk : 9 ≤ N.val) (hN : N.val ≤ 2 ^ 34) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  dot_prelude
  split
  iterate 9 (exfalso; omega)
  simp only [CoreModels.core.array.Array.as_slice,
    CoreModels.rust_primitives.slice.array_as_slice, bind_ok]
  have e1 : lhs.to_slice.val = lhs.val := Array.val_to_slice lhs
  have e2 : rhs.to_slice.val = rhs.val := Array.val_to_slice rhs
  refine WP.spec_mono (hax_reshaped.dot_product_chunked.spec hv hp30 lhs.to_slice rhs.to_slice
    (by rw [e1, e2]; omega) (by rw [e1]; exact hl) (by rw [e2]; exact hr)
    (by rw [e1]; omega)) fun c hc => ?_
  have h2 := hc.2
  rw [e1, e2, hlen] at h2
  exact ⟨hc.1, toField_of_dotNat hodd _ _ _ c h2⟩

/-- `dot_product::<N>` on canonical inputs is canonical and stands for the field dot product.

It needs `N <= 2^34`, which its `const` assertion states, and `p >= 2^30`, which the reduction of
the `u128` accumulator in the arm for `N >= 9` relies on and nothing checks (see `Reduce`). -/
theorem monty_31.MontyField31.dot_product.toField (hf : FieldValid finst p mu) {P : ℕ}
    (hP : p.val = P) (hp30 : 2 ^ 30 ≤ P)
    (hz : finst.MONTY_ZERO ⦃ z => Canonical P z ∧ toField P z = 0 ⦄)
    {N : Std.Usize} (lhs rhs : Array (Element FP) N)
    (hl : ∀ x ∈ lhs.val, Canonical P x) (hr : ∀ x ∈ rhs.val, Canonical P x)
    (hN : N.val ≤ 2 ^ 34) :
    monty_31.MontyField31.Insts.P3_fieldFieldPrimeCharacteristicRing.dot_product finst lhs rhs
      ⦃ c => Canonical P c ∧ toField P c = dotField P lhs.val rhs.val N.val ⦄ := by
  have h : N.val = 0 ∨ N.val = 1 ∨ N.val = 2 ∨ N.val = 3 ∨ N.val = 4 ∨ N.val = 5 ∨ N.val = 6 ∨
      N.val = 7 ∨ N.val = 8 ∨ 9 ≤ N.val := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact monty_31.MontyField31.dot_product.arm0 hf hP hz lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm1 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm2 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm3 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm4 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm5 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm6 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm7 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm8 hf hP lhs rhs hl hr h
  · exact monty_31.MontyField31.dot_product.arm_chunked hf hP hp30 lhs rhs hl hr h hN

end Plonky3Lean.Proofs.Monty31
