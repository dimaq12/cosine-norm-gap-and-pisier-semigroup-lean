/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import CosineNormGapAndPisier.CosineSequenceThreeHalves

/-!
# Cosine functions with values in a ring and the local `3/2` law

A cosine function with values in a (not necessarily commutative) ring `A` is a map `C : ℝ → A` with
`C 0 = 1` and `C (t + s) + C (t - s) = 2 C(t) C(s)`. No continuity or measurability is assumed.

## Algebra

* `C` is even, and its values commute as soon as `2` is left cancellable in `A` (in particular in
  every real algebra);
* `C (n t) = Tₙ(C t)` for every integer `n`, where `Tₙ` is the Chebyshev polynomial of the first
  kind; this holds in every ring;
* the duplication and triplication identities, in terms of `E = 1 - C t` and `D = C t - 1`:
  `1 - C (2t) = 4E - 2E²`, `C (2t) - 1 = 2D² + 4D`, `C (2t) - C t = (2 C t + 1)(C t - 1)`,
  `1 - C (3t) = E (3 - 2E)²`, `C (3t) - 1 = D (3 + 2D)²`.

## Local law

Let `A` be a real seminormed algebra, `q < 3/2`, and `‖C t - 1‖ ≤ q` for `0 < t ≤ t₀`. Then for
`κ = 1 / (2 (2 - q)) < 1` one has `‖C (t / 2^k) - 1‖ ≤ κ^k ‖C t - 1‖` for `0 < t ≤ t₀`, and
`‖C t - 1‖ ≤ κ^k q` for `0 < t ≤ t₀ / 2^k`. Consequently `C t → 1` in norm as `t → 0`, and
`limsup_{t → 0+} ‖C t - 1‖ < 3/2` if and only if `C t → 1` as `t → 0`.

The constant `3/2` is the range of the doubling argument used here. It is not claimed to be optimal
for functions on the real line, in contrast with the case of cosine sequences.
-/

set_option linter.dupNamespace false

open Polynomial Filter Topology
open scoped ENNReal

namespace CosineNormGapAndPisier.CosineFunction

open CosineSequenceThreeHalves

/-- A cosine function with values in a ring: `C 0 = 1` and d'Alembert's functional equation
`C (t + s) + C (t - s) = 2 C(t) C(s)`. -/
structure CosineFunction (A : Type*) [Ring A] where
  /-- The underlying map. -/
  toFun : ℝ → A
  /-- The value at zero is one. -/
  zero' : toFun 0 = 1
  /-- D'Alembert's functional equation. -/
  dalembert' : ∀ t s, toFun (t + s) + toFun (t - s) = 2 * toFun t * toFun s

namespace CosineFunction

section Ring

variable {A : Type*} [Ring A]

instance instFunLike : FunLike (CosineFunction A) ℝ A where
  coe := toFun
  coe_injective C C' h := by cases C; cases C'; congr

/-- Two cosine functions with the same values are equal. -/
@[ext] theorem ext {C C' : CosineFunction A} (h : ∀ t, C t = C' t) : C = C' := DFunLike.ext _ _ h

/-- The coercion of a cosine function given by explicit data. -/
@[simp] theorem coe_mk (f : ℝ → A) (h0 h1) : ⇑(⟨f, h0, h1⟩ : CosineFunction A) = f := rfl

/-- `C 0 = 1`. -/
@[simp] theorem map_zero (C : CosineFunction A) : C 0 = 1 := C.zero'

/-- D'Alembert's functional equation `C (t + s) + C (t - s) = 2 C(t) C(s)`. -/
theorem dalembert (C : CosineFunction A) (t s : ℝ) : C (t + s) + C (t - s) = 2 * C t * C s :=
  C.dalembert' t s

/-- The constant cosine function `1`. -/
instance instInhabited : Inhabited (CosineFunction A) := ⟨⟨fun _ => 1, rfl, fun _ _ => by norm_num⟩⟩

/-- A cosine function is even. No cancellation property of the ring is needed. -/
theorem map_neg (C : CosineFunction A) (t : ℝ) : C (-t) = C t := by
  have h := C.dalembert 0 t
  rw [zero_add, zero_sub, map_zero, mul_one, two_mul] at h
  exact add_left_cancel h

/-- A cosine function only depends on the absolute value of its argument. -/
theorem map_abs (C : CosineFunction A) (t : ℝ) : C |t| = C t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact C.map_neg t

/-- In every ring, `2 C(t) C(s) = 2 C(s) C(t)`. -/
theorem two_mul_mul_comm (C : CosineFunction A) (t s : ℝ) :
    2 * (C t * C s) = 2 * (C s * C t) := by
  rw [← mul_assoc, ← mul_assoc, ← C.dalembert, ← C.dalembert, add_comm t s, ← C.map_neg (t - s),
    neg_sub]

/-- The values of a cosine function commute when `2` is left cancellable. -/
theorem commute_of_isLeftRegular (C : CosineFunction A) (h2 : IsLeftRegular (2 : A)) (t s : ℝ) :
    Commute (C t) (C s) :=
  h2 (C.two_mul_mul_comm t s)

/-- The values of a cosine function in a real algebra commute. -/
theorem commute [Algebra ℝ A] (C : CosineFunction A) (t s : ℝ) : Commute (C t) (C s) := by
  have h : IsUnit (2 : A) := by
    have h := (IsUnit.mk0 (2 : ℝ) two_ne_zero).map (algebraMap ℝ A)
    rwa [map_ofNat] at h
  exact C.commute_of_isLeftRegular h.isRegular.left t s

private theorem apply_nat_mul_aux (C : CosineFunction A) (n : ℕ) (t : ℝ) :
    C (n * t) = aeval (C t) (Chebyshev.T ℤ (n : ℤ)) ∧
      C ((n + 1) * t) = aeval (C t) (Chebyshev.T ℤ ((n : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨by push_cast; exact h1, ?_⟩
    have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by push_cast; ring
    have h := C.dalembert t ((n + 1) * t)
    rw [show t - (n + 1) * t = -(n * t) by ring, C.map_neg] at h
    have h2 : aeval (C t) (2 : ℤ[X]) = (2 : A) := map_ofNat _ 2
    have hT : aeval (C t) (Chebyshev.T ℤ ((n : ℤ) + 2)) = C (t + (n + 1) * t) := by
      rw [Chebyshev.T_add_two, map_sub, map_mul, map_mul, aeval_X, h2, ← h0, ← h1, ← h,
        add_sub_cancel_right]
    rw [e, hT]
    congr 1
    push_cast; ring

/-- `C (n t) = Tₙ(C t)` for every integer `n`, in an arbitrary ring; here `Tₙ` is the Chebyshev
polynomial of the first kind with integer coefficients. -/
theorem apply_int_mul (C : CosineFunction A) (n : ℤ) (t : ℝ) :
    C (n * t) = aeval (C t) (Chebyshev.T ℤ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using (C.apply_nat_mul_aux m t).1
  · rw [Chebyshev.T_neg, ← (C.apply_nat_mul_aux m t).1, ← C.map_neg]
    congr 1
    push_cast; ring

/-- `C (n t) = Tₙ(C t)` for every natural number `n`, in an arbitrary ring. -/
theorem apply_nat_mul (C : CosineFunction A) (n : ℕ) (t : ℝ) :
    C (n * t) = aeval (C t) (Chebyshev.T ℤ n) := (C.apply_nat_mul_aux n t).1

/-- `C (n t) = Tₙ(C t)` with `Tₙ` regarded as a polynomial with real coefficients. -/
theorem apply_int_mul_real [Algebra ℝ A] (C : CosineFunction A) (n : ℤ) (t : ℝ) :
    C (n * t) = aeval (C t) (Chebyshev.T ℝ n) := by
  rw [apply_int_mul, ← Chebyshev.map_T (algebraMap ℤ ℝ) n, aeval_map_algebraMap]

/-- `C (2t) = 2 C(t)² - 1`. -/
theorem apply_two_mul (C : CosineFunction A) (t : ℝ) : C (2 * t) = 2 * C t ^ 2 - 1 := by
  have h := C.dalembert t t
  rw [sub_self, map_zero, ← two_mul, mul_assoc, ← sq] at h
  exact eq_sub_of_add_eq h

/-- `C (3t) = 4 C(t)³ - 3 C(t)`. -/
theorem apply_three_mul (C : CosineFunction A) (t : ℝ) : C (3 * t) = 4 * C t ^ 3 - 3 * C t := by
  have h := C.dalembert t (2 * t)
  rw [show t + 2 * t = 3 * t by ring, show t - 2 * t = -t by ring, C.map_neg,
    C.apply_two_mul] at h
  rw [eq_sub_of_add_eq h]
  noncomm_ring

/-- `1 - C (2t) = 2 (1 - C t)(1 + C t)`. -/
theorem one_sub_apply_two_mul (C : CosineFunction A) (t : ℝ) :
    1 - C (2 * t) = 2 * ((1 - C t) * (1 + C t)) := by
  rw [apply_two_mul]; noncomm_ring

/-- With `E = 1 - C t`: `1 - C (2t) = 4 E - 2 E²`. -/
theorem one_sub_apply_two_mul' (C : CosineFunction A) (t : ℝ) :
    1 - C (2 * t) = 4 * (1 - C t) - 2 * (1 - C t) ^ 2 := by
  rw [apply_two_mul]; noncomm_ring

/-- With `D = C t - 1`: `C (2t) - 1 = 2 D² + 4 D`. -/
theorem apply_two_mul_sub_one (C : CosineFunction A) (t : ℝ) :
    C (2 * t) - 1 = 2 * (C t - 1) ^ 2 + 4 * (C t - 1) := by
  rw [apply_two_mul]; noncomm_ring

/-- `C (2t) - C t = (2 C t + 1)(C t - 1)`. -/
theorem apply_two_mul_sub_apply (C : CosineFunction A) (t : ℝ) :
    C (2 * t) - C t = (2 * C t + 1) * (C t - 1) := by
  rw [apply_two_mul]; noncomm_ring

/-- With `E = 1 - C t`: `1 - C (3t) = E (3 - 2 E)²`. -/
theorem one_sub_apply_three_mul (C : CosineFunction A) (t : ℝ) :
    1 - C (3 * t) = (1 - C t) * (3 - 2 * (1 - C t)) ^ 2 := by
  rw [apply_three_mul]; noncomm_ring

/-- With `D = C t - 1`: `C (3t) - 1 = D (3 + 2 D)²`. -/
theorem apply_three_mul_sub_one (C : CosineFunction A) (t : ℝ) :
    C (3 * t) - 1 = (C t - 1) * (3 + 2 * (C t - 1)) ^ 2 := by
  rw [apply_three_mul]; noncomm_ring

end Ring

section Norm

variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℝ A] (C : CosineFunction A)

/-- **Geometric decay along dyadic times.** If `‖C s - 1‖ ≤ q < 3/2` for `0 < s ≤ t₀`, then
`‖C (t / 2^k) - 1‖ ≤ (2 (2 - q))^{-k} ‖C t - 1‖` for all `0 < t ≤ t₀` and all `k`. -/
theorem norm_apply_div_two_pow_sub_one_le {q t₀ : ℝ} (hq : q < 3 / 2)
    (h : ∀ s ∈ Set.Ioc 0 t₀, ‖C s - 1‖ ≤ q) {t : ℝ} (ht : t ∈ Set.Ioc 0 t₀) (k : ℕ) :
    ‖C (t / 2 ^ k) - 1‖ ≤ (1 / (2 * (2 - q))) ^ k * ‖C t - 1‖ := by
  have hT (j : ℕ) : aeval (C (t / 2 ^ k)) (Chebyshev.T ℤ (2 ^ j)) = C (2 ^ j * (t / 2 ^ k)) := by
    have := C.apply_nat_mul (2 ^ j) (t / 2 ^ k)
    push_cast at this
    exact this.symm
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have key := norm_one_sub_le_pow_mul (C (t / 2 ^ k)) hq k fun j hj => by
    rw [hT, norm_sub_rev]
    refine h _ ⟨mul_pos (by positivity) (div_pos ht.1 hk), le_trans ?_ ht.2⟩
    rw [← mul_div_assoc, div_le_iff₀ hk, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hj.le) ht.1.le
  rwa [hT, mul_div_cancel₀ _ hk.ne', norm_sub_rev, norm_sub_rev 1] at key

/-- **Uniform rate.** If `‖C s - 1‖ ≤ q < 3/2` for `0 < s ≤ t₀`, then
`‖C t - 1‖ ≤ (2 (2 - q))^{-k} q` for all `0 < t ≤ t₀ / 2^k`. -/
theorem norm_apply_sub_one_le_of_le_div {q t₀ : ℝ} (hq : q < 3 / 2)
    (h : ∀ s ∈ Set.Ioc 0 t₀, ‖C s - 1‖ ≤ q) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 (t₀ / 2 ^ k)) :
    ‖C t - 1‖ ≤ (1 / (2 * (2 - q))) ^ k * q := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have ht' : t * 2 ^ k ∈ Set.Ioc 0 t₀ := ⟨mul_pos ht.1 hk, (le_div_iff₀ hk).1 ht.2⟩
  have key := C.norm_apply_div_two_pow_sub_one_le hq h ht' k
  rw [mul_div_cancel_right₀ _ hk.ne'] at key
  exact key.trans (mul_le_mul_of_nonneg_left (h _ ht') (pow_nonneg (factor_pos_lt_one hq).1.le k))

omit [NormedAlgebra ℝ A] in
/-- Two-sided neighbourhoods of `0` and right neighbourhoods of `0` give the same norm limit, since
a cosine function is even and `C 0 = 1`. -/
theorem tendsto_nhds_zero_iff :
    Tendsto C (𝓝 0) (𝓝 1) ↔ Tendsto (fun t => ‖C t - 1‖) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun h => (tendsto_iff_norm_sub_tendsto_zero.1 h).mono_left nhdsWithin_le_nhds,
    fun h => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (gt_mem_nhds hε))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [dist_eq_norm, ← C.map_abs]
  rcases (abs_nonneg t).eq_or_lt with h0 | h0
  · rw [← h0, C.map_zero, sub_self, norm_zero]
    exact hε
  · exact hb ⟨h0, by simpa using ht⟩

/-- **Local zero-`3/2` law, eventual form.** If for some `q < 3/2` the bound `‖C t - 1‖ ≤ q` holds
for all sufficiently small `t > 0`, then `C t → 1` in norm as `t → 0`. Neither completeness of the
algebra nor continuity of `C` is assumed. -/
theorem tendsto_one_of_eventually_le {q : ℝ} (hq : q < 3 / 2)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖C t - 1‖ ≤ q) : Tendsto C (𝓝 0) (𝓝 1) := by
  obtain ⟨t₀, ht₀, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  rw [tendsto_nhds_zero_iff]
  obtain ⟨h0, h1⟩ := factor_pos_lt_one hq
  have hlim : Tendsto (fun K : ℕ => (1 / (2 * (2 - q))) ^ K * q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const q
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hpos : 0 < t₀ / 2 ^ k := div_pos ht₀ (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hpos] with t ht
  exact (C.norm_apply_sub_one_le_of_le_div hq (fun s hs => hb hs) k ht).trans_lt hk

/-- **Local zero-`3/2` law.** If `‖C t - 1‖ ≤ q < 3/2` for `0 < t ≤ t₀`, where `t₀ > 0`, then
`‖C t - 1‖ → 0` as `t → 0+`. -/
theorem local_three_halves {q t₀ : ℝ} (hq : q < 3 / 2) (ht₀ : 0 < t₀)
    (h : ∀ t ∈ Set.Ioc 0 t₀, ‖C t - 1‖ ≤ q) :
    Tendsto (fun t => ‖C t - 1‖) (𝓝[>] 0) (𝓝 0) :=
  C.tendsto_nhds_zero_iff.1 <| C.tendsto_one_of_eventually_le hq <| by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht using h t ht

/-- **Local zero-`3/2` law, upper limit form.** `limsup_{t → 0+} ‖C t - 1‖ < 3/2` if and only if
`C t → 1` in norm as `t → 0`. The upper limit is taken in `[0, ∞]`, so that local boundedness is
not presupposed. -/
theorem limsup_lt_three_halves_iff :
    limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) < 3 / 2 ↔ Tendsto C (𝓝 0) (𝓝 1) := by
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := exists_between h
    obtain ⟨q, hq, hx⟩ := exists_real_of_lt_three_halves hy'
    refine C.tendsto_one_of_eventually_le (q := max q 0) (max_lt hq (by norm_num)) ?_
    filter_upwards [eventually_lt_of_limsup_lt hy] with t ht
    have ht := ht.le
    rw [← hx, ← ofReal_norm] at ht
    rcases ENNReal.ofReal_le_ofReal_iff'.1 ht with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · exact h1.trans (le_max_right _ _)
  · intro h
    have h1 : Tendsto (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp (C.tendsto_nhds_zero_iff.1 h)
      simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using h2
    rw [h1.limsup_eq]
    exact ENNReal.div_pos (by norm_num) (by finiteness)

end Norm

end CosineFunction

end CosineNormGapAndPisier.CosineFunction
