/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import CosineNormGapAndPisier.CosineFunction

/-!
# Norm continuous cosine functions and bounded generators

Let `C : ℝ → A` be a cosine function with values in a real Banach algebra `A`: `C 0 = 1` and
`C (t + s) + C (t - s) = 2 C(t) C(s)`. No regularity is assumed beyond what is stated.

* If `C t → 1` in norm as `t → 0`, then `C` is norm continuous on `ℝ`, twice differentiable in
  norm, and there is a unique `a` in `A` with `C t = ∑ t^{2n} aⁿ / (2n)!` for all real `t`.
* Conversely, if a cosine function is given by this series, then
  `‖C t - 1‖ ≤ (t² ‖a‖ / 2) cosh (|t| √‖a‖)` and
  `‖C t - 1 - (t²/2) a‖ ≤ (t⁴ ‖a‖² / 24) cosh (|t| √‖a‖)`. In particular `C t → 1` and
  `2 (C t - 1) / t² → a` in norm as `t → 0`.
* Norm convergence to `1` at `0` is equivalent to a bound `‖C t - 1‖ ≤ K t²` for `|t| ≤ 1`.
* For operators on a real or complex Banach space, norm convergence to `1` at `0` implies that the
  infinitesimal generator `x ↦ lim 2 (C(t) x - x) / t²` is defined everywhere and bounded.

## Method

Continuity follows from `C(t + 2h) - C(t) = 2 (C(t + h) - C(t)) + 2 C(t + h)(C(h) - 1)`. The
primitive `S(t) = ∫₀ᵗ C` satisfies `S(t + r) - S(t - r) = 2 C(t) S(r)`, and `S(r)` is
invertible for some `r`.
Hence `C` is as regular as its primitive, so it is twice differentiable, and `C'' = C a` with
`a = C''(0)`. Repeated integration of this equation gives the series.

It is not proved here that the series defines a cosine function for every element `a`, nor that a
strongly continuous operator cosine function with bounded generator is norm continuous.
-/

namespace CosineNormGapAndPisier.CosineBoundedGenerator

open CosineNormGapAndPisier.CosineFunction
open Filter Topology Set
open scoped Nat

/-! ### An estimate for twice integrated functions -/

private theorem hasDerivAt_pow_div_factorial (B : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => B * (t ^ (m + 1) / (m + 1)!)) (B * (t ^ m / m !)) t := by
  have h := ((hasDerivAt_pow (m + 1) t).div_const ((m + 1)! : ℝ)).const_mul B
  convert h using 1
  have h1 : (m ! : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem norm_le_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {T B : ℝ} {m : ℕ} (hf : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ B * (t ^ m / m !)) :
    ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B * (t ^ (m + 1) / (m + 1)!) :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (by simp [h0]) (hasDerivAt_pow_div_factorial B m)
    (fun t ht => hg t (Ico_subset_Icc_self ht))

/-! ### Norm continuity -/

section Generator

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (C : CosineFunction A)

omit [NormedAlgebra ℝ A] in
private theorem exists_bound (h : Tendsto C (𝓝 0) (𝓝 1)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ R → ‖C t‖ ≤ M := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖C t‖ < ‖(1 : A)‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| < 2 ^ k * δ → ‖C t‖ ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨‖(1 : A)‖ + 1, by positivity, fun t ht => (hb (by simpa using ht)).le⟩
    | succ k ih =>
      obtain ⟨M, hM, hk⟩ := ih
      refine ⟨2 * (M * M) + ‖(1 : A)‖, by positivity, fun t ht => ?_⟩
      have h1 : ‖C (t / 2)‖ ≤ M := hk _ (by
        rw [abs_div, abs_two, div_lt_iff₀ two_pos]; rw [pow_succ] at ht; linarith)
      have h2 : C t = (C (t / 2) * C (t / 2) + C (t / 2) * C (t / 2)) - 1 := by
        have := C.apply_two_mul (t / 2)
        rw [mul_div_cancel₀ t two_ne_zero, sq, two_mul] at this
        exact this
      rw [h2]
      have h3 : ‖C (t / 2) * C (t / 2)‖ ≤ M * M :=
        (norm_mul_le _ _).trans (mul_le_mul h1 h1 (norm_nonneg _) hM)
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_add_le (C (t / 2) * C (t / 2)) (C (t / 2) * C (t / 2))]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / δ) one_lt_two
  obtain ⟨M, hM, hkM⟩ := key k
  exact ⟨M, hM, fun t ht => hkM t (ht.trans_lt ((div_lt_iff₀ hδ).1 hk))⟩

/-- A cosine function that converges in norm to `1` at `0` is norm continuous on the whole line. -/
theorem continuous_of_tendsto_one (h : Tendsto C (𝓝 0) (𝓝 1)) : Continuous C := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨M, hM, hMb⟩ := exists_bound C h (|t| + 1)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖C s - 1‖ < ε / (4 * (M + 1)) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  set η : ℝ := min (δ / 2) 1 with hη
  have hη0 : 0 < η := by positivity
  have key : ∀ k : ℕ, ∀ s : ℝ, |s| ≤ η / 2 ^ k →
      ‖C (t + s) - C t‖ ≤ ε / 2 + 2 * M / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs1 : |s| ≤ 1 := by
        rw [pow_zero, div_one] at hs
        exact hs.trans (min_le_right _ _)
      have h1 := hMb (t + s) ((abs_add_le _ _).trans (by linarith))
      have h2 := hMb t (by linarith)
      have h3 := norm_sub_le (C (t + s)) (C t)
      rw [pow_zero, div_one]
      linarith
    | succ k ih =>
      intro s hs
      have hs2 : |2 * s| ≤ η / 2 ^ k := by
        rw [abs_mul, abs_two]
        rw [pow_succ, ← div_div, le_div_iff₀ two_pos] at hs
        linarith
      have hsη : |s| ≤ η := hs.trans (div_le_self hη0.le (one_le_pow₀ one_le_two))
      have h1 := ih _ hs2
      have h2 : ‖C (t + s)‖ ≤ M := hMb (t + s) ((abs_add_le _ _).trans (by
        linarith [hsη.trans (min_le_right _ _)]))
      have h3 : ‖C s - 1‖ ≤ ε / (4 * (M + 1)) :=
        (hb (by rw [Real.dist_eq, sub_zero]; linarith [hsη.trans (min_le_left _ _)])).le
      have h4 : C (t + s) - C t + (C (t + s) - C t) =
          (C (t + 2 * s) - C t) - (C (t + s) * (C s - 1) + C (t + s) * (C s - 1)) := by
        have h5 := C.dalembert (t + s) s
        rw [show t + s + s = t + 2 * s by ring, show t + s - s = t by ring] at h5
        rw [eq_sub_of_add_eq h5]
        noncomm_ring
      have h6 : ‖C (t + s) - C t + (C (t + s) - C t)‖ = 2 * ‖C (t + s) - C t‖ := by
        rw [← two_smul ℝ, norm_smul]; norm_num
      have h7 : ‖C (t + s) * (C s - 1)‖ ≤ ε / 4 := by
        calc _ ≤ ‖C (t + s)‖ * ‖C s - 1‖ := norm_mul_le _ _
          _ ≤ (M + 1) * (ε / (4 * (M + 1))) :=
            mul_le_mul (by linarith) h3 (norm_nonneg _) (by linarith)
          _ = ε / 4 := by field_simp
      rw [h4] at h6
      have h8 := norm_sub_le (C (t + 2 * s) - C t)
        (C (t + s) * (C s - 1) + C (t + s) * (C s - 1))
      have h9 := norm_add_le (C (t + s) * (C s - 1)) (C (t + s) * (C s - 1))
      have h10 : 2 * M / 2 ^ (k + 1) = 2 * M / 2 ^ k / 2 := by rw [pow_succ, div_div]
      rw [h10]
      linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * M / ε) one_lt_two
  refine ⟨η / 2 ^ k, by positivity, fun {s} hs => ?_⟩
  rw [Real.dist_eq] at hs
  have h1 := key k (s - t) hs.le
  rw [add_sub_cancel] at h1
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  have h2 : 2 * M / 2 ^ k < ε / 2 := by
    rw [div_lt_iff₀ hε] at hk
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Differentiability and the differential equation -/

private theorem eq_of_hasDerivAt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (f' t) t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have h : ∀ s, HasDerivAt (fun s => f s - g s) 0 s := fun s => by
    have h1 := (hf s).sub (hg s)
    rw [sub_self] at h1
    exact h1
  have h1 := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  simp only [h0, sub_self] at h1
  exact sub_eq_zero.1 h1

/-- A cosine function that converges in norm to `1` at `0` is twice differentiable in norm and
solves `C'' = C a`, `C'(0) = 0` for some element `a`. -/
theorem exists_hasDerivAt_of_tendsto_one [CompleteSpace A] (h : Tendsto C (𝓝 0) (𝓝 1)) :
    ∃ (a : A) (C' : ℝ → A), C' 0 = 0 ∧ (∀ t, HasDerivAt C (C' t) t) ∧
      ∀ t, HasDerivAt C' (C t * a) t := by
  have hc := continuous_of_tendsto_one C h
  set S : ℝ → A := fun t => ∫ s in (0 : ℝ)..t, C s with hS
  have hS' : ∀ t, HasDerivAt S (C t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hS0 : S 0 = 0 := by simp [hS]
  have hplus : ∀ {f f' : ℝ → A}, (∀ t, HasDerivAt f (f' t) t) → ∀ t s : ℝ,
      HasDerivAt (fun s => f (t + s)) (f' (t + s)) s := fun hf t s =>
    (hf (t + s)).comp_const_add t s
  have hminus : ∀ {f f' : ℝ → A}, (∀ t, HasDerivAt f (f' t) t) → ∀ t s : ℝ,
      HasDerivAt (fun s => f (t - s)) (-f' (t - s)) s := fun hf t s =>
    (hf (t - s)).comp_const_sub t s
  have hadd : ∀ t s : ℝ, S (t + s) - S (t - s) = 2 * C t * S s := by
    intro t s
    refine eq_of_hasDerivAt_eq (f' := fun s => 2 * C t * C s) (f := fun s => S (t + s) - S (t - s))
      (g := fun s => 2 * C t * S s) (fun s => ?_) (fun s => (hS' s).const_mul _) ?_ s
    · have h1 := (hplus hS' t s).sub (hminus hS' t s)
      rw [sub_neg_eq_add, C.dalembert] at h1
      exact h1
    · simp [hS0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, IsUnit (S r) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hS' 0)
    rw [C.map_zero] at h1
    have h2 : ∀ᶠ x in 𝓝 (1 : A), IsUnit x := Units.isOpen.mem_nhds isUnit_one
    obtain ⟨r, hr, hr0⟩ := ((h1.eventually h2).and self_mem_nhdsWithin).exists
    refine ⟨r, ?_⟩
    rw [zero_add, hS0, sub_zero] at hr
    have hr1 : r ≠ 0 := hr0
    have h3 := hr.smul (Units.mk0 r hr1)
    change IsUnit (r • r⁻¹ • S r) at h3
    rwa [smul_smul, mul_inv_cancel₀ hr1, one_smul] at h3
  obtain ⟨w, hw⟩ := hr
  have hCS : ∀ t, C t = (1 / 2 : ℝ) • ((S (t + r) - S (t - r)) * ((w⁻¹ : Aˣ) : A)) := by
    intro t
    rw [hadd, ← hw, mul_assoc, Units.mul_inv, mul_one, two_mul, ← two_smul ℝ, smul_smul]
    norm_num
  have hdiff : ∀ {f f' : ℝ → A}, (∀ t, HasDerivAt f (f' t) t) → ∀ t,
      HasDerivAt (fun t => (1 / 2 : ℝ) • ((f (t + r) - f (t - r)) * ((w⁻¹ : Aˣ) : A)))
        ((1 / 2 : ℝ) • ((f' (t + r) - f' (t - r)) * ((w⁻¹ : Aˣ) : A))) t := fun hf t =>
    ((((hf (t + r)).comp_add_const t r).sub
      ((hf (t - r)).comp_sub_const t r)).mul_const _).const_smul (1 / 2 : ℝ)
  set C₁ : ℝ → A := fun t => (1 / 2 : ℝ) • ((C (t + r) - C (t - r)) * ((w⁻¹ : Aˣ) : A)) with hC₁
  set C₂ : ℝ → A := fun t => (1 / 2 : ℝ) • ((C₁ (t + r) - C₁ (t - r)) * ((w⁻¹ : Aˣ) : A)) with hC₂
  have hd1 : ∀ t, HasDerivAt C (C₁ t) t := fun t => by
    have h1 := hdiff hS' t
    rwa [← funext hCS] at h1
  have hd2 : ∀ t, HasDerivAt C₁ (C₂ t) t := hdiff hd1
  have hzero : ∀ x : A, x = -x → x = 0 := fun x hx => by
    have h1 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [hx]; exact add_neg_cancel x
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hC₁0 : C₁ 0 = 0 := by
    apply hzero
    have h1 := hminus hd1 0 0
    simp only [zero_sub, C.map_neg, neg_zero] at h1
    exact (hd1 0).unique h1
  refine ⟨C₂ 0, C₁, hC₁0, hd1, fun t => ?_⟩
  have h1 : ∀ s, C₁ (t + s) - C₁ (t - s) = 2 * C t * C₁ s := fun s => by
    have h2 := (hplus hd1 t s).add (hminus hd1 t s)
    have h3 := (hd1 s).const_mul (2 * C t)
    rw [← sub_eq_add_neg] at h2
    refine h2.unique ?_
    convert h3 using 1
    funext s
    exact C.dalembert t s
  have h2 : C₂ t + C₂ t = 2 * C t * C₂ 0 := by
    have h3 := (hplus hd2 t 0).sub (hminus hd2 t 0)
    have h4 := (hd2 0).const_mul (2 * C t)
    rw [sub_neg_eq_add, add_zero, sub_zero] at h3
    refine h3.unique ?_
    convert h4 using 1
    funext s
    exact h1 s
  have h3 : C₂ t = C t * C₂ 0 := by
    have h4 : (2 : ℝ) • C₂ t = (2 : ℝ) • (C t * C₂ 0) := by
      rw [two_smul, two_smul, h2, mul_assoc, two_mul]
    exact smul_right_injective A (two_ne_zero (α := ℝ)) h4
  rw [← h3]
  exact hd2 t

/-! ### The power series -/

omit [NormedAlgebra ℝ A] in
private theorem norm_pow_le_mul (a : A) (n : ℕ) : ‖a ^ n‖ ≤ (‖(1 : A)‖ + 1) * ‖a‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (norm_pow_le' a hn).trans (le_mul_of_one_le_left (by positivity) (by simp))

private theorem term_eq (t α : ℝ) (hα : 0 ≤ α) (n : ℕ) :
    (|t| * √α) ^ (2 * n) / (2 * n)! = t ^ (2 * n) / (2 * n)! * α ^ n := by
  rw [mul_pow, pow_mul √α, Real.sq_sqrt hα, pow_mul |t|, sq_abs, ← pow_mul]
  ring

/-- For every element `a` of a real Banach algebra the series `∑ t^{2n} aⁿ / (2n)!` converges. -/
theorem summable_series [CompleteSpace A] (a : A) (t : ℝ) :
    Summable fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n := by
  refine Summable.of_norm_bounded
    (((Real.hasSum_cosh (|t| * √‖a‖)).summable).mul_left (‖(1 : A)‖ + 1)) fun n => ?_
  have h0 : 0 ≤ t ^ (2 * n) / ((2 * n)! : ℝ) := by rw [pow_mul]; positivity
  rw [norm_smul, Real.norm_of_nonneg h0, term_eq t _ (norm_nonneg a)]
  nlinarith [mul_le_mul_of_nonneg_left (norm_pow_le_mul a n) h0]

private theorem hasDerivAt_partial_one (a : A) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k)
      (∑ k ∈ Finset.range n, (t ^ (2 * k + 1) / (2 * k + 1)! : ℝ) • a ^ (k + 1)) t := by
  simp only [Finset.sum_range_succ' _ n, mul_zero, pow_zero]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range n, (t ^ (2 * (k + 1)) / (2 * (k + 1))! : ℝ) • a ^ (k + 1))
      (∑ k ∈ Finset.range n, (t ^ (2 * k + 1) / (2 * k + 1)! : ℝ) • a ^ (k + 1)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h := (hasDerivAt_pow_div_factorial 1 (2 * k + 1) t).smul_const (a ^ (k + 1))
    simpa only [one_mul, mul_add, mul_one] using h
  exact hsum.add_const _

private theorem hasDerivAt_partial_two (a : A) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range n, (t ^ (2 * k + 1) / (2 * k + 1)! : ℝ) • a ^ (k + 1))
      ((∑ k ∈ Finset.range n, (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k) * a) t := by
  rw [Finset.sum_mul]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := (hasDerivAt_pow_div_factorial 1 (2 * k) t).smul_const (a ^ (k + 1))
  simpa only [one_mul, smul_mul_assoc, pow_succ] using h

private theorem norm_sub_partial_le {a : A} {C' : ℝ → A} (h0 : C' 0 = 0)
    (h1 : ∀ t, HasDerivAt C (C' t) t) (h2 : ∀ t, HasDerivAt C' (C t * a) t) {T M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ‖C t‖ ≤ M) (n : ℕ) :
    ∀ t ∈ Icc 0 T, ‖C t - ∑ k ∈ Finset.range n, (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k‖ ≤
      M * ‖a‖ ^ n * (t ^ (2 * n) / (2 * n)!) := by
  induction n with
  | zero => intro t ht; simpa using hM t ht
  | succ n ih =>
    have hA := norm_le_of_deriv (T := T) (B := M * ‖a‖ ^ (n + 1)) (m := 2 * n)
      (f := fun t => C' t -
        ∑ k ∈ Finset.range n, (t ^ (2 * k + 1) / (2 * k + 1)! : ℝ) • a ^ (k + 1))
      (fun t => (h2 t).sub (hasDerivAt_partial_two a n t)) (by simp [h0]) (fun t ht => by
        rw [← sub_mul]
        refine (norm_mul_le _ _).trans ?_
        refine (mul_le_mul_of_nonneg_right (ih t ht) (norm_nonneg a)).trans (le_of_eq ?_)
        rw [pow_succ]; ring)
    exact norm_le_of_deriv (T := T) (B := M * ‖a‖ ^ (n + 1)) (m := 2 * n + 1)
      (fun t => (h1 t).sub (hasDerivAt_partial_one a n t))
      (by simp [Finset.sum_range_succ']) hA

/-- **Norm convergence at zero gives the cosine series.** If `C t → 1` in norm as `t → 0`, then
there is an element `a` with `C t = ∑ t^{2n} aⁿ / (2n)!` for all real `t`. -/
theorem exists_hasSum_of_tendsto_one [CompleteSpace A] (h : Tendsto C (𝓝 0) (𝓝 1)) :
    ∃ a : A, ∀ t : ℝ, HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) (C t) := by
  obtain ⟨a, C', h0, h1, h2⟩ := exists_hasDerivAt_of_tendsto_one C h
  have main : ∀ t : ℝ, 0 ≤ t →
      HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) (C t) := by
    intro t ht
    obtain ⟨M, -, hM⟩ := exists_bound C h t
    have hb : ∀ n : ℕ, _ := fun n => norm_sub_partial_le C h0 h1 h2 (T := t) (M := M)
      (fun s hs => hM s (by rw [abs_of_nonneg hs.1]; exact hs.2)) n t ⟨ht, le_rfl⟩
    have hlim : Tendsto (fun n : ℕ => M * ‖a‖ ^ n * (t ^ (2 * n) / (2 * n)!)) atTop (𝓝 0) := by
      have h3 := (Real.hasSum_cosh (|t| * √‖a‖)).summable.tendsto_atTop_zero.const_mul M
      rw [mul_zero] at h3
      refine h3.congr fun n => ?_
      rw [term_eq t _ (norm_nonneg a)]; ring
    have h4 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k)
        atTop (𝓝 (C t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      rw [norm_sub_rev]
      exact hb n
    have h5 := (summable_series a t).hasSum
    rwa [tendsto_nhds_unique h5.tendsto_sum_nat h4] at h5
  refine ⟨a, fun t => ?_⟩
  have h3 := main |t| (abs_nonneg t)
  rw [C.map_abs] at h3
  simpa only [pow_mul, sq_abs] using h3

private theorem norm_sub_partial_le_cosh {a : A} {x : A} {t : ℝ}
    (h : HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) x) {m : ℕ} (hm : 0 < m) :
    ‖x - ∑ k ∈ Finset.range m, (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k‖ ≤
      t ^ (2 * m) / (2 * m)! * ‖a‖ ^ m * Real.cosh (|t| * √‖a‖) := by
  have h1 := (hasSum_nat_add_iff' m).2 h
  have h2 := (Real.hasSum_cosh (|t| * √‖a‖)).mul_left (t ^ (2 * m) / (2 * m)! * ‖a‖ ^ m)
  refine h1.norm_le_of_bounded h2 fun n => ?_
  have h0 : ∀ j : ℕ, 0 ≤ t ^ (2 * j) := fun j => by rw [pow_mul]; positivity
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (h0 _) (by positivity)),
    term_eq t _ (norm_nonneg a)]
  have h3 : ‖a ^ (n + m)‖ ≤ ‖a‖ ^ (n + m) := norm_pow_le' a (by omega)
  have h4 : ((2 * m)! : ℝ) * (2 * n)! ≤ (2 * (n + m))! := by
    have := Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (2 * m) (2 * n))
    rw [show 2 * m + 2 * n = 2 * (n + m) by ring] at this
    exact_mod_cast this
  calc t ^ (2 * (n + m)) / (2 * (n + m))! * ‖a ^ (n + m)‖
      ≤ t ^ (2 * (n + m)) / ((2 * m)! * (2 * n)!) * ‖a‖ ^ (n + m) :=
        mul_le_mul (div_le_div_of_nonneg_left (h0 _) (by positivity) h4) h3 (norm_nonneg _)
          (div_nonneg (h0 _) (by positivity))
    _ = _ := by
        rw [show 2 * (n + m) = 2 * m + 2 * n by ring, pow_add, add_comm n m, pow_add]
        field_simp

section Estimates

variable {C} {a : A}
  (h : ∀ t : ℝ, HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) (C t))

include h

/-- **Quadratic estimate.** If `C t = ∑ t^{2n} aⁿ / (2n)!`, then
`‖C t - 1‖ ≤ (t² ‖a‖ / 2) cosh (|t| √‖a‖)` for all real `t`. -/
theorem norm_sub_one_le (t : ℝ) :
    ‖C t - 1‖ ≤ t ^ 2 / 2 * ‖a‖ * Real.cosh (|t| * √‖a‖) := by
  simpa using norm_sub_partial_le_cosh (h t) one_pos

/-- **Second order estimate.** If `C t = ∑ t^{2n} aⁿ / (2n)!`, then
`‖C t - 1 - (t²/2) a‖ ≤ (t⁴ ‖a‖² / 24) cosh (|t| √‖a‖)` for all real `t`. -/
theorem norm_sub_one_sub_smul_le (t : ℝ) :
    ‖C t - 1 - (t ^ 2 / 2 : ℝ) • a‖ ≤ t ^ 4 / 24 * ‖a‖ ^ 2 * Real.cosh (|t| * √‖a‖) := by
  have h1 := norm_sub_partial_le_cosh (h t) two_pos
  have h2 : ((2 * 2)! : ℝ) = 24 := by norm_num [Nat.factorial]
  have h3 : ∑ k ∈ Finset.range 2, (t ^ (2 * k) / (2 * k)! : ℝ) • a ^ k =
      1 + (t ^ 2 / 2 : ℝ) • a := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [h2, h3, ← sub_sub] at h1
  exact h1

/-- If `C t = ∑ t^{2n} aⁿ / (2n)!`, then `2 (C t - 1) / t² → a` in norm as `t → 0`. -/
theorem tendsto_second_difference :
    Tendsto (fun t : ℝ => (2 / t ^ 2 : ℝ) • (C t - 1)) (𝓝[≠] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => t ^ 2 / 12 * ‖a‖ ^ 2 * Real.cosh (|t| * √‖a‖))
      (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => t ^ 2 / 12 * ‖a‖ ^ 2 * Real.cosh (|t| * √‖a‖) :=
      ((continuous_pow 2).div_const _ |>.mul continuous_const).mul
        (Real.continuous_cosh.comp (continuous_abs.mul continuous_const))
    have h1 := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have h1 : (2 / t ^ 2 : ℝ) • (C t - 1) - a =
      (2 / t ^ 2 : ℝ) • (C t - 1 - (t ^ 2 / 2 : ℝ) • a) := by
    rw [smul_sub _ (C t - 1), smul_smul]
    have : 2 / t ^ 2 * (t ^ 2 / 2) = 1 := by field_simp
    rw [this, one_smul]
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_one_sub_smul_le h t) (by positivity)).trans
    (le_of_eq ?_)
  field_simp
  ring

/-- **Converse.** A cosine function given by the series `∑ t^{2n} aⁿ / (2n)!` converges in norm to
`1` as `t → 0`. -/
theorem tendsto_one_of_hasSum : Tendsto C (𝓝 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous fun t : ℝ => t ^ 2 / 2 * ‖a‖ * Real.cosh (|t| * √‖a‖) :=
    ((continuous_pow 2).div_const _ |>.mul continuous_const).mul
      (Real.continuous_cosh.comp (continuous_abs.mul continuous_const))
  have h1 := hcont.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at h1
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_sub_one_le h) h1

end Estimates

variable [CompleteSpace A]

/-- The element `a` in the cosine series is unique. -/
theorem existsUnique_hasSum_of_tendsto_one (h : Tendsto C (𝓝 0) (𝓝 1)) :
    ∃! a : A, ∀ t : ℝ, HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) (C t) := by
  obtain ⟨a, ha⟩ := exists_hasSum_of_tendsto_one C h
  exact ⟨a, ha, fun b hb =>
    tendsto_nhds_unique (tendsto_second_difference hb) (tendsto_second_difference ha)⟩

/-- A cosine function in a real Banach algebra converges in norm to `1` at `0` if and only if it is
given by the series `∑ t^{2n} aⁿ / (2n)!` for some element `a`. -/
theorem tendsto_one_iff_exists_eq_tsum :
    Tendsto C (𝓝 0) (𝓝 1) ↔
      ∃ a : A, ∀ t : ℝ, C t = ∑' n : ℕ, (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_hasSum_of_tendsto_one C h
    exact ⟨a, fun t => (ha t).tsum_eq.symm⟩
  · rintro ⟨a, ha⟩
    exact tendsto_one_of_hasSum (a := a) fun t => ha t ▸ (summable_series a t).hasSum

/-- Norm convergence to `1` at `0` is equivalent to a quadratic bound `‖C t - 1‖ ≤ K t²` for
`|t| ≤ 1`. -/
theorem tendsto_one_iff_exists_quadratic_bound :
    Tendsto C (𝓝 0) (𝓝 1) ↔ ∃ K : ℝ, ∀ t : ℝ, |t| ≤ 1 → ‖C t - 1‖ ≤ K * t ^ 2 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_hasSum_of_tendsto_one C h
    refine ⟨‖a‖ / 2 * Real.cosh √‖a‖, fun t ht => (norm_sub_one_le ha t).trans ?_⟩
    have h1 : Real.cosh (|t| * √‖a‖) ≤ Real.cosh √‖a‖ := by
      rw [Real.cosh_le_cosh, abs_mul, abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) ht
    calc _ ≤ t ^ 2 / 2 * ‖a‖ * Real.cosh √‖a‖ := by gcongr
      _ = _ := by ring
  · rintro ⟨K, hK⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => K * t ^ 2) (𝓝 0) (𝓝 0) := by
      have := ((continuous_pow 2).const_mul K).tendsto (0 : ℝ)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    exact hK t (by simpa using ht)

end Generator

/-! ### Operators -/

section Operators

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `HasGeneratorAt C x y` means that `x` belongs to the domain of the infinitesimal generator of
the operator cosine function `C` and that the generator maps `x` to `y`, that is,
`(2 / t²) (C(t) x - x) → y` as `t → 0`, `t ≠ 0`. -/
def HasGeneratorAt (C : CosineFunction (X →L[𝕜] X)) (x y : X) : Prop :=
  Tendsto (fun t : ℝ => ((2 / t ^ 2 : ℝ) : 𝕜) • (C t x - x)) (𝓝[≠] 0) (𝓝 y)

/-- **The generator is bounded.** If an operator cosine function on a Banach space satisfies
`‖C t - 1‖ → 0` as `t → 0`, then its generator is everywhere defined and equal to a bounded
operator `a`, and `C t = ∑ t^{2n} aⁿ / (2n)!` in operator norm. -/
theorem exists_bounded_generator [CompleteSpace X] (C : CosineFunction (X →L[𝕜] X))
    (h : Tendsto C (𝓝 0) (𝓝 1)) :
    ∃ a : X →L[𝕜] X, (∀ x y : X, HasGeneratorAt C x y ↔ y = a x) ∧
      ∀ t : ℝ, HasSum (fun n : ℕ => ((t ^ (2 * n) / (2 * n)! : ℝ) : 𝕜) • a ^ n) (C t) := by
  let _ : NormedAlgebra ℝ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℝ 𝕜 (X →L[𝕜] X)
  obtain ⟨a, ha⟩ := exists_hasSum_of_tendsto_one C h
  have hsmul : ∀ (r : ℝ) (b : X →L[𝕜] X), r • b = (r : 𝕜) • b := fun r b => by
    rw [← algebraMap_smul 𝕜 r b, RCLike.algebraMap_eq_ofReal]
  refine ⟨a, fun x y => ?_, fun t => by simpa only [hsmul] using ha t⟩
  have h1 : HasGeneratorAt C x (a x) := by
    have h2 := ((ContinuousLinearMap.apply 𝕜 X x).continuous.tendsto a).comp
      (tendsto_second_difference ha)
    refine h2.congr fun t => ?_
    simp [hsmul]
  exact ⟨fun h2 => tendsto_nhds_unique h2 h1, fun h2 => h2 ▸ h1⟩

end Operators

end CosineNormGapAndPisier.CosineBoundedGenerator
