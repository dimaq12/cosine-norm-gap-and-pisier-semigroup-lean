/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# B-convexity and the quadratic average of sign sums

Signs are elements of `ℤˣ = {1, -1}`, acting on an additive group. A normed space `X` is
*B-convex with parameters* `(k, η)` if for any `k` vectors of the closed unit ball there are signs `θ` with
`‖∑ θ i • x i‖ ≤ (1 - η) * k`.

The main result converts this statement about one choice of signs into a statement about the
quadratic average over all signs: with
`averageDefect k η = min (3 * η / 2 ^ (k + 2)) (η ^ 2 / (4 * k ^ 2))`,
one has, for arbitrary vectors `x i`,
`∑ θ, ‖∑ i, θ i • x i‖ ^ 2 ≤ 2 ^ k * (1 - averageDefect k η) * k * ∑ i, ‖x i‖ ^ 2`.

The averaged inequality is stable under square summation. Hence, for every finite type `Ω`, the
space `PiLp 2 (fun _ : Ω => X)` is B-convex with parameters `(k, averageDefect k η / 2)`. The
parameters do not depend on the cardinality of `Ω`. The norm of `PiLp 2` is the square root of the
unnormalised sum; passing to the uniform probability measure on `Ω` multiplies all norms by one
common factor, so it changes neither B-convexity parameters nor operator norms.
-/

open Finset

namespace CosineNormGapAndPisier.BConvexAverage

variable {X : Type*} [NormedAddCommGroup X]

/-- `X` is B-convex with parameters `(k, η)`: for any `k` vectors in the closed unit ball there
are signs for which the signed sum has norm at most `(1 - η) * k`. -/
def IsBConvexWith (X : Type*) [NormedAddCommGroup X] (k : ℕ) (η : ℝ) : Prop :=
  ∀ x : Fin k → X, (∀ i, ‖x i‖ ≤ 1) → ∃ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ≤ (1 - η) * k

/-- `X` is B-convex if it is B-convex with parameters `(k, η)` for some `k ≥ 1` and `η > 0`. -/
def IsBConvex (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ η : ℝ, 0 < η ∧ IsBConvexWith X k η

/-- The gain in the quadratic average of sign sums obtained from B-convexity with parameters
`(k, η)`. -/
noncomputable def averageDefect (k : ℕ) (η : ℝ) : ℝ :=
  min (3 * η / 2 ^ (k + 2)) (η ^ 2 / (4 * (k : ℝ) ^ 2))

/-- The averaged gain is positive when `η` is positive. -/
theorem averageDefect_pos {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) : 0 < averageDefect k η := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold averageDefect
  positivity

/-- The averaged gain is nonnegative when `η` is nonnegative. -/
theorem averageDefect_nonneg {k : ℕ} {η : ℝ} (hη : 0 ≤ η) : 0 ≤ averageDefect k η := by
  unfold averageDefect
  positivity

/-- The parameter `η` of B-convexity never exceeds one. -/
theorem IsBConvexWith.le_one {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η) (hk : 0 < k) : η ≤ 1 := by
  obtain ⟨θ, hθ⟩ := h 0 (by simp)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hη
  have h1 : (1 - η) * k < 0 := mul_neg_of_neg_of_pos (by linarith) hk'
  linarith [norm_nonneg (∑ i, θ i • (0 : Fin k → X) i)]

/-- Decreasing `η` preserves B-convexity with parameters `(k, η)`. -/
theorem IsBConvexWith.mono {k : ℕ} {η η' : ℝ} (h : IsBConvexWith X k η) (hη : η' ≤ η) :
    IsBConvexWith X k η' := by
  intro x hx
  obtain ⟨θ, hθ⟩ := h x hx
  exact ⟨θ, hθ.trans (by gcongr)⟩

/-- A signed sum is bounded by the sum of the norms. -/
theorem norm_signSum_le {ι : Type*} [Fintype ι] (θ : ι → ℤˣ) (x : ι → X) :
    ‖∑ i, θ i • x i‖ ≤ ∑ i, ‖x i‖ :=
  (norm_sum_le _ _).trans (by simp)

private lemma sum_sq_lower {ι : Type*} [Fintype ι] (a : ι → ℝ) (i j : ι) :
    (∑ l, a l) ^ 2 + (a i - a j) ^ 2 ≤ Fintype.card ι * ∑ l, a l ^ 2 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := a)
  have key : ∑ p, ∑ q, (a p - a q) ^ 2
      = 2 * (Fintype.card ι * ∑ l, a l ^ 2) - 2 * (∑ l, a l) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, mul_assoc]
    ring
  have h0 : ∀ p q, (a p - a q) ^ 2 ≤ ∑ q, (a p - a q) ^ 2 := fun p q =>
    single_le_sum (f := fun q => (a p - a q) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ q)
  have h1 : ∑ q, (a i - a q) ^ 2 + ∑ q, (a j - a q) ^ 2 ≤ ∑ p, ∑ q, (a p - a q) ^ 2 := by
    rw [← sum_pair (f := fun p => ∑ q, (a p - a q) ^ 2) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [h0 i j, h0 j i]

private lemma sum_le_of_one_small {ι : Type*} [Fintype ι] (f : ι → ℝ) (i₀ : ι) {A d : ℝ}
    (hA : ∀ i, f i ≤ A) (h0 : f i₀ ≤ A - d) : ∑ i, f i ≤ Fintype.card ι * A - d := by
  classical
  have h1 : ∑ i, f i ≤ ∑ i, (A - if i = i₀ then d else 0) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact h ▸ h0
    · simpa using hA i
  simpa [sum_sub_distrib] using h1

/-- The normalised case `∑ ‖x i‖² = k` of the averaged inequality. -/
private lemma average_normalised [NormedSpace ℝ X] {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 ≤ η) (x : Fin k → X) (hx : ∑ i, ‖x i‖ ^ 2 = k) :
    ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2 ≤ 2 ^ k * (1 - averageDefect k η) * k * k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hη1 := h.le_one hk
  have hS0 : 0 ≤ ∑ i, ‖x i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hle : ∀ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := fun θ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_signSum_le θ x) 2
  have hcard : (Fintype.card (Fin k → ℤˣ) : ℝ) = 2 ^ k := by simp
  have hSk : (∑ i, ‖x i‖) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun i => ‖x i‖)
    rw [hx, card_univ, Fintype.card_fin] at this
    linarith
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  by_cases hb : ∀ i, ‖x i‖ ≤ 1 + η / 2
  · -- all norms are nearly at most one: apply the definition to the rescaled vectors
    have hc : (0 : ℝ) < 1 + η / 2 := by positivity
    obtain ⟨θ, hθ⟩ := h (fun i => (1 + η / 2)⁻¹ • x i) fun i => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc]
      simpa using hb i
    have h3 : ‖∑ i, θ i • x i‖ ≤ (1 - η / 2) * k := by
      have e : ∑ i, θ i • (1 + η / 2)⁻¹ • x i = (1 + η / 2)⁻¹ • ∑ i, θ i • x i := by
        rw [smul_sum]
        exact sum_congr rfl fun i _ => smul_comm _ _ _
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc] at hθ
      nlinarith [mul_nonneg (sq_nonneg η) hk'.le]
    have h4 : ‖∑ i, θ i • x i‖ ^ 2 ≤ (k : ℝ) ^ 2 - 3 * η / 4 * k ^ 2 := by
      calc ‖∑ i, θ i • x i‖ ^ 2 ≤ ((1 - η / 2) * k) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ _ := by
            have : (1 - η / 2) ^ 2 ≤ 1 - 3 * η / 4 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (k : ℝ))]
    have h5 := sum_le_of_one_small (fun θ : Fin k → ℤˣ => ‖∑ i, θ i • x i‖ ^ 2) θ
      (fun θ => (hle θ).trans hSk) h4
    rw [hcard] at h5
    have h6 : 2 ^ k * averageDefect k η ≤ 3 * η / 4 := by
      calc 2 ^ k * averageDefect k η ≤ 2 ^ k * (3 * η / 2 ^ (k + 2)) := by
            gcongr; exact min_le_left _ _
        _ = 3 * η / 4 := by rw [pow_add]; field_simp; norm_num
    nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg (k : ℝ))]
  · -- one norm is large, another is at most one: use the variance of the norms
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    obtain ⟨j, hj⟩ : ∃ j, ‖x j‖ ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ _i : Fin k, (1 : ℝ) < ∑ i, ‖x i‖ ^ 2 :=
        sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, mem_univ _⟩ fun i _ => by nlinarith [hcon i]
      simp [hx] at this
    have h3 := sum_sq_lower (fun i => ‖x i‖) i j
    simp only [hx, Fintype.card_fin] at h3
    have h4 : (η / 2) ^ 2 ≤ (‖x i‖ - ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : averageDefect k η * k ^ 2 ≤ η ^ 2 / 4 := by
      calc averageDefect k η * k ^ 2 ≤ η ^ 2 / (4 * (k : ℝ) ^ 2) * k ^ 2 := by
            gcongr; exact min_le_right _ _
        _ = η ^ 2 / 4 := by field_simp
    calc ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2
        ≤ ∑ _θ : Fin k → ℤˣ, (1 - averageDefect k η) * k * k :=
          sum_le_sum fun θ _ => (hle θ).trans (by nlinarith)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; ring

/-- **Averaged form of B-convexity.** If `X` is B-convex with parameters `(k, η)`, the sum over all
signs of the squared norms of the signed sums of `k` arbitrary vectors is at most
`2 ^ k * (1 - averageDefect k η) * k * ∑ ‖x i‖ ^ 2`. Without B-convexity the factor
`1 - averageDefect k η` is replaced by `1`. -/
theorem sum_norm_sq_signSum_le [NormedSpace ℝ X] {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 ≤ η) (x : Fin k → X) :
    ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2
      ≤ 2 ^ k * (1 - averageDefect k η) * k * ∑ i, ‖x i‖ ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hT0 : 0 ≤ ∑ i, ‖x i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hT0.eq_or_lt with hT | hT
  · have hz : ∀ i, x i = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖x i‖)).1 hT.symm i (mem_univ i)
      simpa using this
    simp [hz]
  · set T := ∑ i, ‖x i‖ ^ 2
    have hc : (0 : ℝ) < k / T := by positivity
    have hs : ∀ v : X, ‖√(k / T) • v‖ ^ 2 = k / T * ‖v‖ ^ 2 := fun v => by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc.le]
    have h1 := average_normalised h hk hη (fun i => √(k / T) • x i) (by
      simp only [hs, ← mul_sum]
      exact div_mul_cancel₀ _ hT.ne')
    have e : ∀ θ : Fin k → ℤˣ, ∑ i, θ i • √(k / T) • x i = √(k / T) • ∑ i, θ i • x i := fun θ => by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    simp only [e, hs, ← mul_sum] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hT] at h1
    have h2 : (k : ℝ) * ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2
        ≤ k * (2 ^ k * (1 - averageDefect k η) * k * T) := h1.trans (by ring_nf; rfl)
    exact le_of_mul_le_mul_left h2 hk'

/-- The averaged inequality for functions on a finite type with the quadratic norm, with the same
constant as in `sum_norm_sq_signSum_le`. -/
theorem sum_norm_sq_signSum_piLp_le [NormedSpace ℝ X] {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 ≤ η) {Ω : Type*} [Fintype Ω] (z : Fin k → PiLp 2 fun _ : Ω => X) :
    ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • z i‖ ^ 2
      ≤ 2 ^ k * (1 - averageDefect k η) * k * ∑ i, ‖z i‖ ^ 2 := by
  have e : ∀ (θ : Fin k → ℤˣ) (ω : Ω), (∑ i, θ i • z i) ω = ∑ i, θ i • z i ω := fun θ ω => by
    simp [Units.smul_def]
  simp only [PiLp.norm_sq_eq_of_L2, e]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin k))), mul_sum]
  exact sum_le_sum fun ω _ => sum_norm_sq_signSum_le h hk hη fun i => z i ω

private lemma isBConvexWith_piLp_real [NormedSpace ℝ X] {k : ℕ} {η : ℝ}
    (h : IsBConvexWith X k η) (hk : 0 < k) (hη : 0 ≤ η) (Ω : Type*) [Fintype Ω] :
    IsBConvexWith (PiLp 2 fun _ : Ω => X) k (averageDefect k η / 2) := by
  intro z hz
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hβ : averageDefect k η ≤ 1 := by
    have h1 := h.le_one hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine (min_le_right _ _).trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  by_contra hcon
  push Not at hcon
  have hpos : 0 ≤ (1 - averageDefect k η / 2) * k := mul_nonneg (by linarith) hk'.le
  have h1 : ∑ _θ : Fin k → ℤˣ, ((1 - averageDefect k η / 2) * (k : ℝ)) ^ 2
      < ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • z i‖ ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun θ _ => pow_lt_pow_left₀ (hcon θ) hpos two_ne_zero
  have h3 : ∑ i, ‖z i‖ ^ 2 ≤ k := by
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
          sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hz i)
      _ = k := by simp
  have h4 := sum_norm_sq_signSum_piLp_le h hk hη z
  have h5 : 2 ^ k * (1 - averageDefect k η) * k * ∑ i, ‖z i‖ ^ 2
      ≤ 2 ^ k * (1 - averageDefect k η) * k * k := by
    have : 0 ≤ 1 - averageDefect k η := by linarith
    gcongr
  have h6 : (Fintype.card (Fin k → ℤˣ) : ℝ) = 2 ^ k := by simp
  rw [sum_const, card_univ, nsmul_eq_mul, h6] at h1
  have h7 : 2 ^ k * (1 - averageDefect k η) * k * k
      ≤ 2 ^ k * ((1 - averageDefect k η / 2) * (k : ℝ)) ^ 2 := by
    have : 1 - averageDefect k η ≤ (1 - averageDefect k η / 2) ^ 2 := by
      nlinarith [sq_nonneg (averageDefect k η)]
    calc 2 ^ k * (1 - averageDefect k η) * k * k
        = 2 ^ k * ((1 - averageDefect k η) * k ^ 2) := by ring
      _ ≤ 2 ^ k * ((1 - averageDefect k η / 2) ^ 2 * k ^ 2) := by gcongr
      _ = _ := by ring
  linarith

/-- **B-convexity passes to functions on a finite set with the quadratic norm.** If `X`, a normed
space over the real or complex field `𝕜`, is B-convex with parameters `(k, η)`, then for every
finite type `Ω` the space of functions `Ω → X` with the quadratic norm is B-convex with parameters
`(k, averageDefect k η / 2)`, which do not depend on `Ω`. -/
theorem IsBConvexWith.piLp (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] {k : ℕ} {η : ℝ}
    (h : IsBConvexWith X k η) (hk : 0 < k) (hη : 0 ≤ η) (Ω : Type*) [Fintype Ω] :
    IsBConvexWith (PiLp 2 fun _ : Ω => X) k (averageDefect k η / 2) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  exact isBConvexWith_piLp_real h hk hη Ω

/-- B-convexity with parameters `(k, η)` passes to functions on the sign cube `{1, -1}^m`, with
parameters `(k, averageDefect k η / 2)` independent of the dimension `m`. -/
theorem IsBConvexWith.signCube (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] {k : ℕ} {η : ℝ}
    (h : IsBConvexWith X k η) (hk : 0 < k) (hη : 0 ≤ η) (m : ℕ) :
    IsBConvexWith (PiLp 2 fun _ : Fin m → ℤˣ => X) k (averageDefect k η / 2) :=
  h.piLp 𝕜 hk hη _

end CosineNormGapAndPisier.BConvexAverage
