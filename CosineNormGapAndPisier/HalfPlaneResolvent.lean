/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.NoiseComplexTime

/-!
# The resolvent of the number operator on the open right half-plane

Let `P t = walshPoisson ℂ ι Y t` be the Walsh–Poisson semigroup and `R λ = resolvent ι Y λ` the
resolvent of the number operator. `NoiseComplexTime` supplies two facts: the family is contractive
on the nonnegative real axis, and the **block identity**

`(1 - exp (-λ t) • P t) * R λ = ∫ u in 0..t, exp (-λ u) • P u`,

whose right-hand side has norm at most `t`. This file turns those into a bound for `R λ` on the
whole open right half-plane, from the single quantitative hypothesis

`‖(1 + P t)⁻¹‖ ≤ K₀`  for all `t > 0`,

which `WalshPoissonSemigroup.norm_inverse_one_add_walshPoisson_le` provides for a B-convex space
with `K₀ = k * 2 ^ k / averageDefect k η`, uniformly in the number of coordinates.

## The two bounds

Write `λ = σ + i τ` with `σ > 0`.

* Taking `t = 1` in the block identity and bounding the integral by `∫_0^1 exp (-σ u) du`
  gives `‖R λ‖ ≤ 1 / σ` (`norm_resolvent_le_inv_re`). No hypothesis on the space is used.
* Taking `t₀ = π / |τ|` makes `exp (-λ t₀) = -exp (-σ t₀)`, so the block factor becomes
  `1 + c • P t₀` with `c = exp (-σ t₀) ∈ (0, 1)`, and one obtains
  `‖R λ‖ ≤ 2 π K₀ / |τ|` whenever `σ · 2 π K₀ ≤ |τ|`
  (`norm_resolvent_le_of_inverse_bound`).

Combining them, `‖R λ‖ * |τ| ≤ 2 π K₀` for every `λ` in the open right half-plane
(`norm_resolvent_mul_abs_im_le`), hence `‖R λ‖ ≤ min (1 / σ) (2 π K₀ / |τ|)` when `τ ≠ 0`
(`norm_resolvent_le_min`) and finally

`‖λ‖ * ‖R λ‖ ≤ 1 + 2 π K₀`      (`norm_mul_norm_resolvent_le`),

with `1 + 2 π K₀` independent of `λ`, of the number of coordinates and of the space.

## The inverse of `1 + c • P t`

The hypothesis bounds the inverse of `1 + P t`, whereas the block identity at `t₀ = π / |τ|`
produces `1 + c • P t₀` with `c = exp (-σ t₀)` strictly between `0` and `1`. Expanding
`(1 + c • P t₀)⁻¹` as a Neumann series in `c • P t₀` gives only `(1 - c)⁻¹`, which is useless
precisely in the regime that matters, `c → 1`. **The correct expansion is around `1 + P t₀`, where
the perturbation is `(1 - c) • P t₀`, and is small exactly when `c` is close to `1`.** Moreover no
inverse of `1 + c • P t₀` is ever needed: writing

`1 + P t₀ = (1 + c • P t₀) + (1 - c) • P t₀`,

multiplying by `R λ` and applying `(1 + P t₀)⁻¹` on the left yields

`R λ = (1 + P t₀)⁻¹ ∫_0^{t₀} exp (-λ u) P u du + (1 - c) • (1 + P t₀)⁻¹ (P t₀ R λ)`,

so that `‖R λ‖ ≤ K₀ t₀ + (1 - c) K₀ ‖R λ‖`. Since `1 - c ≤ σ t₀`, the second term is absorbed
into the left-hand side as soon as `σ t₀ K₀ ≤ 1/2`, i.e. as soon as `σ · 2 π K₀ ≤ |τ|`; in the
complementary range `1 / σ < 2 π K₀ / |τ|` and the first bound already suffices. The argument uses
only the a priori finiteness of `‖R λ‖`, never a geometric series, and the same device gives the
first bound (`one_sub_exp_mul_norm_resolvent_le`).
-/

set_option maxSynthPendingDepth 3

open Finset

namespace CosineNormGapAndPisier.HalfPlaneResolvent

open BConvexAverage WalshPoissonSemigroup NoiseComplexTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### Two elementary scalar facts -/

/-- The primitive of `u ↦ exp (-σ u)` on a compact interval starting at the origin. -/
private lemma integral_exp_neg_mul {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Real.exp (-σ * u)) = (1 - Real.exp (-σ * t)) / σ := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun v : ℝ => (1 - Real.exp (-σ * v)) / σ) (Real.exp (-σ * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => -σ * v) (-σ) u := by
      simpa using (hasDerivAt_id u).const_mul (-σ)
    have h2 := ((hasDerivAt_const u (1 : ℝ)).sub h1.exp).div_const σ
    convert h2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp

/-- A purely imaginary half-period: `exp (i x) = -1` when `|x| = π`. -/
private lemma exp_ofReal_mul_I_of_abs_eq_pi {x : ℝ} (hx : |x| = Real.pi) :
    Complex.exp ((x : ℂ) * Complex.I) = -1 := by
  rcases (abs_eq Real.pi_pos.le).1 hx with h | h
  · rw [h]; exact Complex.exp_pi_mul_I
  · rw [h, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The real part of `-λ u` for a real `u`. -/
private lemma neg_mul_ofReal_re (lam : ℂ) (u : ℝ) : (-lam * (u : ℂ)).re = -lam.re * u := by
  simp [Complex.mul_re]

/-! ### A sharpened bound for the block integral -/

/-- **The block integral, bounded by the scalar Laplace integral.** For `re λ > 0` and `t ≥ 0`,
`‖∫ u in 0..t, exp (-λ u) • P u‖ ≤ (1 - exp (-re λ · t)) / re λ`. This refines
`NoiseComplexTime.norm_blockIntegral_le`, which gives only the length `t` of the interval; the
refinement is what makes the bound `‖R λ‖ ≤ 1 / re λ` exact. -/
theorem norm_blockIntegral_le_div {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖
      ≤ (1 - Real.exp (-lam.re * t)) / lam.re := by
  have hb : ‖∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖
      ≤ ∫ u in (0 : ℝ)..t, Real.exp (-lam.re * u) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    filter_upwards with u hu
    rw [norm_smul, Complex.norm_exp, neg_mul_ofReal_re]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_noiseSemigroup_ofReal_le hu.1.le)
  exact hb.trans_eq (integral_exp_neg_mul hlam.ne' t)

/-! ### The first bound: `‖R λ‖ ≤ 1 / re λ` -/

variable [CompleteSpace Y]

/-- **The resolvent absorbs the block factor.** Rearranging the block identity as
`R λ = ∫_0^t exp (-λ u) P u du + exp (-λ t) • (P t · R λ)` and using `‖P t‖ ≤ 1` gives
`(1 - exp (-re λ · t)) ‖R λ‖ ≤ ‖∫_0^t exp (-λ u) P u du‖`. No geometric series and no
invertibility of the block factor are needed. -/
theorem one_sub_exp_mul_norm_resolvent_le {lam : ℂ} (hlam : 0 < lam.re) {t : ℝ} (ht : 0 ≤ t) :
    (1 - Real.exp (-lam.re * t)) * ‖resolvent ι Y lam‖
      ≤ ‖∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖ := by
  have hb := blockIdentity (ι := ι) (Y := Y) hlam t
  have hrw : resolvent ι Y lam
      = (∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ))
        + Complex.exp (-lam * (t : ℂ)) • (noiseSemigroup ι Y (t : ℂ) * resolvent ι Y lam) := by
    rw [← hb, sub_mul, one_mul, smul_mul_assoc]
    abel
  have h1 : ‖resolvent ι Y lam‖
      ≤ ‖∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖
        + Real.exp (-lam.re * t) * ‖resolvent ι Y lam‖ := by
    calc ‖resolvent ι Y lam‖
        = ‖(∫ u in (0 : ℝ)..t, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ))
            + Complex.exp (-lam * (t : ℂ))
              • (noiseSemigroup ι Y (t : ℂ) * resolvent ι Y lam)‖ := by rw [← hrw]
      _ ≤ _ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Complex.norm_exp, neg_mul_ofReal_re]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact (norm_mul_le _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_noiseSemigroup_ofReal_le ht))
  linarith

/-- **The resolvent bound on vertical lines.** For every `λ` with `re λ > 0`,
`‖R λ‖ ≤ 1 / re λ`. Only contractivity of the family on the nonnegative real axis is used; no
geometric assumption on `Y` enters. -/
theorem norm_resolvent_le_inv_re {lam : ℂ} (hlam : 0 < lam.re) :
    ‖resolvent ι Y lam‖ ≤ 1 / lam.re := by
  have h1 := one_sub_exp_mul_norm_resolvent_le (ι := ι) (Y := Y) hlam (t := 1) zero_le_one
  have h2 := norm_blockIntegral_le_div (ι := ι) (Y := Y) hlam (t := 1) zero_le_one
  have hc : Real.exp (-lam.re * 1) < 1 := by
    rw [mul_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < 1 - Real.exp (-lam.re * 1) := by linarith
  refine le_of_mul_le_mul_left ((h1.trans h2).trans_eq ?_) hpos
  ring

/-! ### The second bound: `‖R λ‖ ≤ 2 π K₀ / |im λ|` -/

/-- **The resolvent bound near the imaginary axis.** Suppose `‖(1 + P t)⁻¹‖ ≤ K₀` for all `t > 0`.
If `im λ ≠ 0` and `re λ · 2 π K₀ ≤ |im λ|`, then `‖R λ‖ ≤ 2 π K₀ / |im λ|`.

The proof takes `t₀ = π / |im λ|`, so that `exp (-λ t₀) = -exp (-re λ · t₀)` and the block factor
is `1 + c • P t₀` with `c = exp (-re λ · t₀) ∈ (0, 1)`. It then expands around `1 + P t₀`, whose
inverse is the hypothesis, the perturbation `(1 - c) • P t₀` being small precisely because `c` is
close to `1`. -/
theorem norm_resolvent_le_of_inverse_bound {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hinv : ∀ t : ℝ, 0 < t → ‖Ring.inverse (1 + walshPoisson ℂ ι Y t)‖ ≤ K₀)
    {lam : ℂ} (hlam : 0 < lam.re) (him : lam.im ≠ 0)
    (hreg : lam.re * (2 * Real.pi * K₀) ≤ |lam.im|) :
    ‖resolvent ι Y lam‖ ≤ 2 * Real.pi * K₀ / |lam.im| := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = Real.pi / |lam.im| := ⟨_, rfl⟩
  have himpos : 0 < |lam.im| := abs_pos.2 him
  have himne : |lam.im| ≠ 0 := himpos.ne'
  have ht₀pos : 0 < t₀ := ht₀ ▸ div_pos Real.pi_pos himpos
  -- the half-period rotation
  have habs : |(-(lam.im * t₀))| = Real.pi := by
    rw [abs_neg, abs_mul, abs_of_pos ht₀pos, ht₀]
    field_simp
  have hz : Complex.exp (-lam * (t₀ : ℂ)) = -((Real.exp (-lam.re * t₀) : ℝ) : ℂ) := by
    have hsplit : -lam * (t₀ : ℂ)
        = ((-lam.re * t₀ : ℝ) : ℂ) + ((-(lam.im * t₀) : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im]
      constructor <;> ring
    rw [hsplit, Complex.exp_add, exp_ofReal_mul_I_of_abs_eq_pi habs, ← Complex.ofReal_exp]
    ring
  -- the block identity with the reflected factor
  have hb := blockIdentity (ι := ι) (Y := Y) hlam t₀
  have hfac : (1 : CubeFun ι Y →L[ℂ] CubeFun ι Y) + walshPoisson ℂ ι Y t₀
      = (1 - Complex.exp (-lam * (t₀ : ℂ)) • noiseSemigroup ι Y (t₀ : ℂ))
        + ((1 - Real.exp (-lam.re * t₀) : ℝ) : ℂ) • walshPoisson ℂ ι Y t₀ := by
    rw [hz, noiseSemigroup_ofReal, Complex.ofReal_sub, Complex.ofReal_one, neg_smul,
      sub_neg_eq_add, sub_smul, one_smul]
    abel
  have hkey : (1 + walshPoisson ℂ ι Y t₀) * resolvent ι Y lam
      = (∫ u in (0 : ℝ)..t₀, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ))
        + ((1 - Real.exp (-lam.re * t₀) : ℝ) : ℂ)
            • (walshPoisson ℂ ι Y t₀ * resolvent ι Y lam) := by
    rw [hfac, add_mul, hb, smul_mul_assoc]
  have hu := (one_add_walshPoisson_inverse (𝕜 := ℂ) (ι := ι) (X := Y) t₀).1
  have hE : Ring.inverse (1 + walshPoisson ℂ ι Y t₀) * (1 + walshPoisson ℂ ι Y t₀) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hR : resolvent ι Y lam
      = Ring.inverse (1 + walshPoisson ℂ ι Y t₀)
          * (∫ u in (0 : ℝ)..t₀, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ))
        + ((1 - Real.exp (-lam.re * t₀) : ℝ) : ℂ)
            • (Ring.inverse (1 + walshPoisson ℂ ι Y t₀)
                * (walshPoisson ℂ ι Y t₀ * resolvent ι Y lam)) := by
    calc resolvent ι Y lam
        = Ring.inverse (1 + walshPoisson ℂ ι Y t₀)
            * ((1 + walshPoisson ℂ ι Y t₀) * resolvent ι Y lam) := by
          rw [← mul_assoc, hE, one_mul]
      _ = _ := by rw [hkey, mul_add, mul_smul_comm]
  -- the quantitative estimate
  have hc1 : Real.exp (-lam.re * t₀) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_pos hlam ht₀pos])
  have hcsub : 0 ≤ 1 - Real.exp (-lam.re * t₀) := by linarith
  have hI : ‖∫ u in (0 : ℝ)..t₀, Complex.exp (-lam * u) • noiseSemigroup ι Y (u : ℂ)‖ ≤ t₀ :=
    norm_blockIntegral_le hlam.le ht₀pos.le
  have hEn : ‖Ring.inverse (1 + walshPoisson ℂ ι Y t₀)‖ ≤ K₀ := hinv t₀ ht₀pos
  have hKt : ‖resolvent ι Y lam‖
      ≤ K₀ * t₀ + (1 - Real.exp (-lam.re * t₀)) * (K₀ * ‖resolvent ι Y lam‖) := by
    conv_lhs => rw [hR]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans
        (mul_le_mul hEn hI (norm_nonneg _) ((norm_nonneg _).trans hEn))
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcsub]
      refine mul_le_mul_of_nonneg_left ?_ hcsub
      refine (norm_mul_le _ _).trans
        (mul_le_mul hEn ?_ (norm_nonneg _) ((norm_nonneg _).trans hEn))
      exact (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_walshPoisson_le ht₀pos.le))
  have hhalf : (1 - Real.exp (-lam.re * t₀)) * K₀ ≤ 1 / 2 := by
    have hsub : 1 - Real.exp (-lam.re * t₀) ≤ lam.re * t₀ := by
      have := Real.add_one_le_exp (-lam.re * t₀)
      linarith
    have h2 : lam.re * t₀ * K₀ ≤ 1 / 2 := by
      have hform : lam.re * t₀ * K₀ = lam.re * Real.pi * K₀ / |lam.im| := by
        rw [ht₀]; ring
      rw [hform, div_le_iff₀ himpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hsub hK₀.le]
  have hprod : (1 - Real.exp (-lam.re * t₀)) * (K₀ * ‖resolvent ι Y lam‖)
      ≤ 1 / 2 * ‖resolvent ι Y lam‖ :=
    by linarith [mul_le_mul_of_nonneg_right hhalf (norm_nonneg (resolvent ι Y lam))]
  have hfin : ‖resolvent ι Y lam‖ ≤ 2 * (K₀ * t₀) := by linarith
  refine hfin.trans_eq ?_
  rw [ht₀]
  field_simp

/-! ### The two bounds combined -/

/-- **The resolvent decays like `1 / |im λ|`.** For every `λ` with `re λ > 0`,
`‖R λ‖ · |im λ| ≤ 2 π K₀`. The statement is uniform in `λ`, in the number of coordinates and in
the space, and is trivially true on the real axis. -/
theorem norm_resolvent_mul_abs_im_le {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hinv : ∀ t : ℝ, 0 < t → ‖Ring.inverse (1 + walshPoisson ℂ ι Y t)‖ ≤ K₀)
    {lam : ℂ} (hlam : 0 < lam.re) :
    ‖resolvent ι Y lam‖ * |lam.im| ≤ 2 * Real.pi * K₀ := by
  rcases eq_or_ne lam.im 0 with him | him
  · rw [him, abs_zero, mul_zero]
    nlinarith [Real.pi_pos]
  rcases le_or_gt (lam.re * (2 * Real.pi * K₀)) |lam.im| with hreg | hreg
  · have h := norm_resolvent_le_of_inverse_bound hK₀ hinv hlam him hreg
    rwa [le_div_iff₀ (abs_pos.2 him)] at h
  · have h1 := norm_resolvent_le_inv_re (ι := ι) (Y := Y) hlam
    calc ‖resolvent ι Y lam‖ * |lam.im| ≤ 1 / lam.re * |lam.im| := by
          gcongr
      _ ≤ 2 * Real.pi * K₀ := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hlam]
          nlinarith [hreg]

/-- **Lemma 1 of the half-plane estimate.** For every `λ = σ + i τ` with `σ > 0` and `τ ≠ 0`,
`‖R λ‖ ≤ min (1 / σ) (2 π K₀ / |τ|)`. The hypothesis `τ ≠ 0` cannot be dropped as stated: at
`τ = 0` the second entry of the minimum evaluates to `0` under the convention `x / 0 = 0`, and the
inequality would be false. The form valid on the whole half-plane is
`norm_resolvent_mul_abs_im_le`. -/
theorem norm_resolvent_le_min {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hinv : ∀ t : ℝ, 0 < t → ‖Ring.inverse (1 + walshPoisson ℂ ι Y t)‖ ≤ K₀)
    {lam : ℂ} (hlam : 0 < lam.re) (him : lam.im ≠ 0) :
    ‖resolvent ι Y lam‖ ≤ min (1 / lam.re) (2 * Real.pi * K₀ / |lam.im|) :=
  le_min (norm_resolvent_le_inv_re hlam)
    ((le_div_iff₀ (abs_pos.2 him)).2 (norm_resolvent_mul_abs_im_le hK₀ hinv hlam))

/-- **The uniform half-plane resolvent estimate.** If `‖(1 + P t)⁻¹‖ ≤ K₀` for all `t > 0`, then
`‖λ‖ · ‖R λ‖ ≤ 1 + 2 π K₀` for every `λ` in the open right half-plane. The constant depends on
nothing but `K₀`: not on `λ`, not on the number of coordinates, not on the space. -/
theorem norm_mul_norm_resolvent_le {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hinv : ∀ t : ℝ, 0 < t → ‖Ring.inverse (1 + walshPoisson ℂ ι Y t)‖ ≤ K₀)
    {lam : ℂ} (hlam : 0 < lam.re) :
    ‖lam‖ * ‖resolvent ι Y lam‖ ≤ 1 + 2 * Real.pi * K₀ := by
  have h1 := norm_resolvent_le_inv_re (ι := ι) (Y := Y) hlam
  have h2 := norm_resolvent_mul_abs_im_le hK₀ hinv hlam
  have h4 : lam.re * ‖resolvent ι Y lam‖ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left h1 hlam.le
    rwa [mul_one_div, div_self hlam.ne'] at h
  calc ‖lam‖ * ‖resolvent ι Y lam‖
      ≤ (|lam.re| + |lam.im|) * ‖resolvent ι Y lam‖ := by
        gcongr
        exact Complex.norm_le_abs_re_add_abs_im lam
    _ = lam.re * ‖resolvent ι Y lam‖ + ‖resolvent ι Y lam‖ * |lam.im| := by
        rw [abs_of_pos hlam]; ring
    _ ≤ 1 + 2 * Real.pi * K₀ := add_le_add h4 h2

/-! ### The explicit constants for a B-convex space -/

/-- The bound `K₀ = k * 2 ^ k / β`, `β = averageDefect k η`, for the inverse of `1 + P t` in a
space that is B-convex with parameters `(k, η)`; see
`WalshPoissonSemigroup.norm_inverse_one_add_walshPoisson_le`. -/
noncomputable def oneAddInverseBound (k : ℕ) (η : ℝ) : ℝ :=
  k * 2 ^ k / averageDefect k η

/-- The half-plane resolvent constant `M = 1 + 2 π k 2 ^ k / β`, `β = averageDefect k η`, of a
space that is B-convex with parameters `(k, η)`. -/
noncomputable def halfPlaneResolventBound (k : ℕ) (η : ℝ) : ℝ :=
  1 + 2 * Real.pi * oneAddInverseBound k η

/-- The constant `K₀` of a B-convex space is positive. -/
theorem oneAddInverseBound_pos {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    0 < oneAddInverseBound k η := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (mul_pos hk' (by positivity)) (averageDefect_pos hk hη)

/-- The half-plane resolvent constant of a B-convex space is at least one. -/
theorem one_le_halfPlaneResolventBound {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    1 ≤ halfPlaneResolventBound k η := by
  have := oneAddInverseBound_pos hk hη
  have := Real.pi_pos
  rw [halfPlaneResolventBound]
  nlinarith

/-- **The half-plane estimate for a B-convex space, with explicit constants.** If `Y` is B-convex
with parameters `(k, η)`, `k ≥ 1`, `η > 0`, then for every `λ` in the open right half-plane

`‖λ‖ · ‖R λ‖ ≤ 1 + 2 π k 2 ^ k / averageDefect k η`,

a constant depending only on `(k, η)` — in particular not on the number of coordinates `ι`, which
is where the whole point of the estimate lies. -/
theorem norm_mul_norm_resolvent_le_of_isBConvexWith {k : ℕ} {η : ℝ} (hX : IsBConvexWith Y k η)
    (hk : 0 < k) (hη : 0 < η) {lam : ℂ} (hlam : 0 < lam.re) :
    ‖lam‖ * ‖resolvent ι Y lam‖ ≤ halfPlaneResolventBound k η :=
  norm_mul_norm_resolvent_le (oneAddInverseBound_pos hk hη)
    (fun _t ht => norm_inverse_one_add_walshPoisson_le hX hk hη ht.le) hlam

/-- **The two-sided resolvent bound for a B-convex space, with explicit constants.** -/
theorem norm_resolvent_le_min_of_isBConvexWith {k : ℕ} {η : ℝ} (hX : IsBConvexWith Y k η)
    (hk : 0 < k) (hη : 0 < η) {lam : ℂ} (hlam : 0 < lam.re) (him : lam.im ≠ 0) :
    ‖resolvent ι Y lam‖
      ≤ min (1 / lam.re) (2 * Real.pi * oneAddInverseBound k η / |lam.im|) :=
  norm_resolvent_le_min (oneAddInverseBound_pos hk hη)
    (fun _t ht => norm_inverse_one_add_walshPoisson_le hX hk hη ht.le) hlam him

end CosineNormGapAndPisier.HalfPlaneResolvent
