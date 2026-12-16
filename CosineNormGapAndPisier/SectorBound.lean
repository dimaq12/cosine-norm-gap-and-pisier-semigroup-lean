/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.HalfPlaneResolvent

/-!
# From the half-plane resolvent bound to a sector bound in complex time

`HalfPlaneResolvent` proves, for a space `Y` that is B-convex with parameters `(k, η)` and
uniformly in the number of coordinates, the half-plane estimate

`‖λ‖ · ‖R λ‖ ≤ M`  for every `λ` with `re λ > 0`,  `M = 1 + 2 π k 2 ^ k / averageDefect k η`,

where `R λ = resolvent ι Y λ` is the resolvent of the number operator `A = numberOperator ι Y`.
This file turns that single scalar inequality — and nothing else about the space — into a bound
for the operator at **complex** time on a sector:

`‖P z‖ ≤ 2 e M ^ 2`  whenever  `re z > 0` and `|im z| ≤ tan φ₀ · re z`,  `φ₀ = arctan (1/(2(1+M)))`,

with `P z = noiseSemigroup ι Y z`. Both the half-angle `φ₀` and the constant `M_* = 2 e M ^ 2`
depend only on `M`, hence only on the B-convexity parameters `(k, η)`: not on the number of
coordinates and not on the space.

## Why B-convexity may enter only through the resolvent

The explicit spectral sum `P z = ∑ S, exp (-z |S|) Π_S` gives, by the triangle inequality, only
`‖P z‖ ≤ ((|1 + exp (-z)| + |1 - exp (-z)|) / 2) ^ m`, which diverges with the number `m` of
coordinates, and that bound is attained on `ℓ¹`-valued functions. So no argument that estimates
`P z` from the level decomposition alone can work, and none is used here: the geometry of the
space enters exclusively through the hypothesis `‖λ‖ ‖R λ‖ ≤ M`.

The route also bypasses a Dunford–Cauchy Hankel/keyhole contour around `σ(-A) = {0, -1, ..., -m}`:
for `(2π i)⁻¹ ∫_Γ exp (z μ) (μ + A)⁻¹ dμ` to converge and enclose the pole at `0 ∈ σ(-A)`, its two
rays must enter the left half-plane `{re μ < 0}` (so `exp (z μ)` decays) while its small circular
arc around `0` passes to the right of `0` through `{re μ > 0}`, which requires first analytically
continuing the resolvent estimate across `i ℝ \ {0}` into `{re μ < 0}`. Instead, the whole estimate
here is carried out on a single **vertical line** `re λ = σ > 0` strictly inside `{re λ > 0}`,
where the integrand for `A ^ n P t` decays like `|λ|⁻²` and is absolutely integrable.

## The chain

1. **The scalar inverse-Laplace identity on a vertical line.** For `a > 0`, `t > 0` and
   `p = n + 2 ≥ 2`,
   `(1 / 2 π) ∫_ℝ exp (i τ t) / (a + i τ) ^ p dτ = t ^ (p-1) exp (-a t) / (p-1)!`
   (`integral_cexp_mul_I_div_pow`). It is proved with no contour integral at all: the one-sided
   function `s ↦ s ^ (p-1) exp (-a s) · 1_{s > 0}` is continuous and integrable, its Fourier
   transform is computed to be `(a + 2 π i ξ) ^ (-p)` from the elementary Laplace–Gamma integral
   `∫_0^∞ s ^ q exp (-w s) ds = q ! / w ^ (q+1)` (`integral_pow_mul_cexp`, proved by exhibiting an
   antiderivative and integrating it on `(0, ∞)`), that transform is integrable because `p ≥ 2`,
   and Fourier inversion then returns the function. A change of variable `τ = 2 π ξ` converts the
   `2 π`-convention of the Fourier transform into the displayed form.
2. **The Walsh multiplier algebra.** `A ^ n R λ ^ p` is the Walsh multiplier with symbol
   `|S| ^ n (λ + |S|)⁻¹ ^ p` (`numberOperator_pow_mul_resolvent_pow_eq_sum`), `A` commutes with
   `R λ` (`commute_numberOperator_resolvent`), and `A R λ = 1 - λ R λ`
   (`numberOperator_mul_resolvent`). Writing `A ^ n R λ ^ (n+2) = (A R λ) ^ n (R λ) ^ 2` gives
   `‖A ^ n R λ ^ (n+2)‖ ≤ (1 + M) ^ n M ^ 2 / ‖λ‖ ^ 2`
   (`norm_numberOperator_pow_mul_resolvent_pow_le`).
3. **The Bromwich representation.** Level by level, step 1 yields
   `∫_ℝ exp (λ t) A ^ n R λ ^ (n+2) dτ = (2 π t ^ (n+1) / (n+1)!) A ^ n P t`, `λ = σ + i τ`
   (`integral_cexp_smul_numberOperator_pow_mul_resolvent_pow`). Bounding the integral by step 2
   and `∫_ℝ dτ / (σ ^ 2 + τ ^ 2) = π / σ`, and choosing `σ = 1 / t`, gives the derivative bound
   `‖A ^ n P t‖ ≤ (n+1)! e M ^ 2 (1 + M) ^ n / (2 t ^ n)`
   (`norm_numberOperator_pow_mul_noiseSemigroup_le`).
4. **The Taylor series in imaginary time.** The partial sums
   `∑_{n < N} ((-i y) ^ n / n !) A ^ n P t` converge to `P (t + i y)` — level by level, as a finite
   sum of convergent scalar exponential series — and step 3 bounds every partial sum by
   `(e M ^ 2 / 2) ∑_{n < N} (n+1) θ ^ n ≤ 2 e M ^ 2` with `θ = (1 + M) |y| / t ≤ 1/2`
   (`norm_noiseSemigroup_add_mul_I_le`).

## Main results

* `integral_pow_mul_cexp`, `integral_cexp_mul_I_div_pow`: the two scalar ingredients;
* `norm_numberOperator_pow_mul_resolvent_pow_le`, `norm_numberOperator_pow_mul_noiseSemigroup_le`:
  the resolvent-power and derivative bounds;
* `norm_noiseSemigroup_add_mul_I_le`, `norm_noiseSemigroup_le_of_resolvent_bound`: the sector
  bound from a half-plane resolvent bound;
* `norm_noiseSemigroup_le_of_inverse_bound`: the same from `‖(1 + P t)⁻¹‖ ≤ K₀`;
* `norm_noiseSemigroup_le_of_isBConvexWith` and `sectorBound_of_isBConvexWith`: the sector bound
  for a B-convex space, with the explicit angle `bConvexSectorAngle k η` and constant
  `bConvexSectorConstant k η`. The latter is stated exactly in the shape of the hypothesis
  `hbound` of `FirstChaosIsolation.norm_rademacherProjection_le_of_sectorBound`, which together
  with `bConvexSectorAngle_pos` and `bConvexSectorAngle_lt_pi_div_two` it discharges verbatim.

Completeness of `Y` is used from the Bromwich representation onwards, because the operator-valued
integral over a vertical line is a Bochner integral; the scalar ingredients and the whole Walsh
multiplier algebra are free of it.
-/


set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset MeasureTheory Set Filter Nat
open scoped Topology FourierTransform RealInnerProductSpace

namespace CosineNormGapAndPisier.SectorBound

/-! ### The elementary Laplace–Gamma integral -/

private lemma neg_mul_ofReal_re' (w : ℂ) (s : ℝ) : (-(w * (s : ℂ))).re = -w.re * s := by
  simp [Complex.mul_re]

private lemma hasDerivAt_ofReal' (s : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
  simpa using! (hasDerivAt_id s).ofReal_comp

private lemma tendsto_cpow_mul_cexp {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ k * Complex.exp (-(w * s))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) w.re hw).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Complex.norm_exp, neg_mul_ofReal_re', Real.rpow_natCast]

private lemma hasDerivAt_cexp_neg (w : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-(w * u))) (Complex.exp (-(w * s)) * (-w)) s := by
  have h1 : HasDerivAt (fun u : ℝ => -(w * (u : ℂ))) (-w) s := by
    simpa using! ((hasDerivAt_ofReal' s).const_mul w).neg
  simpa using! h1.cexp

private lemma exists_antideriv {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    ∃ F : ℝ → ℂ,
      (∀ s : ℝ, HasDerivAt F ((s : ℂ) ^ q * Complex.exp (-(w * s))) s)
        ∧ F 0 = -((q ! : ℂ) / w ^ (q + 1))
        ∧ Tendsto F atTop (𝓝 0) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  induction q with
  | zero =>
    refine ⟨fun s => -(Complex.exp (-(w * s)) / w), fun s => ?_, ?_, ?_⟩
    · have h := ((hasDerivAt_cexp_neg w s).div_const w).neg
      convert h using 1
      field_simp
    · simp
    · simpa using ((tendsto_cpow_mul_cexp hw 0).div_const w).neg
  | succ q ih =>
    obtain ⟨F, hd, h0, hinf⟩ := ih
    refine ⟨fun s => -((s : ℂ) ^ (q + 1) * Complex.exp (-(w * s)) / w)
        + ((q + 1 : ℂ) / w) * F s, fun s => ?_, ?_, ?_⟩
    · have hp : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (q + 1)) (((q : ℂ) + 1) * (s : ℂ) ^ q) s := by
        simpa using! (hasDerivAt_ofReal' s).pow (q + 1)
      have hm := hp.mul (hasDerivAt_cexp_neg w s)
      have h1 := (hm.div_const w).neg
      have h2 := (hd s).const_mul ((q + 1 : ℂ) / w)
      have h3 := h1.add h2
      convert h3 using 1
      field_simp
      ring
    · show -(((0 : ℝ) : ℂ) ^ (q + 1) * Complex.exp (-(w * ((0 : ℝ) : ℂ))) / w)
          + ((q + 1 : ℂ) / w) * F 0 = -((((q + 1)! : ℕ) : ℂ) / w ^ (q + 1 + 1))
      rw [h0, Nat.factorial_succ]
      have hz : ((0 : ℝ) : ℂ) ^ (q + 1) = 0 := by
        rw [Complex.ofReal_zero]
        exact zero_pow (Nat.succ_ne_zero q)
      rw [hz]
      push_cast
      field_simp
      ring
    · have t1 : Tendsto (fun s : ℝ => -((s : ℂ) ^ (q + 1) * Complex.exp (-(w * s)) / w))
          atTop (𝓝 0) := by
        simpa using ((tendsto_cpow_mul_cexp hw (q + 1)).div_const w).neg
      have t2 : Tendsto (fun s : ℝ => ((q + 1 : ℂ) / w) * F s) atTop (𝓝 0) := by
        simpa using hinf.const_mul ((q + 1 : ℂ) / w)
      simpa using t1.add t2

/-- The one-sided power-times-exponential function is integrable on the positive half-line. -/
theorem integrableOn_pow_mul_cexp {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ q * Complex.exp (-(w * s))) (Ioi 0) := by
  have hb : IntegrableOn (fun x : ℝ => x ^ (q : ℝ) * Real.exp (-w.re * x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (q : ℝ)) (b := w.re)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg q)) one_pos hw
    simpa using h
  refine Integrable.mono' hb (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Complex.norm_exp, neg_mul_ofReal_re', Real.rpow_natCast]

/-- **The elementary Laplace–Gamma integral.** For every complex `w` in the open right half-plane
and every natural number `q`,
`∫_0^∞ s ^ q exp (-w s) ds = q ! / w ^ (q + 1)`. -/
theorem integral_pow_mul_cexp {w : ℂ} (hw : 0 < w.re) (q : ℕ) :
    (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ q * Complex.exp (-(w * s))) = (q ! : ℂ) / w ^ (q + 1) := by
  obtain ⟨F, hd, h0, hinf⟩ := exists_antideriv hw q
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) (integrableOn_pow_mul_cexp hw q)
    hinf, h0, sub_neg_eq_add, zero_add]

/-! ### Elementary quadratic integrals -/

private lemma norm_ofReal_add_mul_I_sq (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_add, add_zero]
  ring

private lemma integrable_inv_sq_add_mul_sq {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    Integrable (fun x : ℝ => (a ^ 2 + (b * x) ^ 2)⁻¹) := by
  have hba : b / a ≠ 0 := div_ne_zero hb ha.ne'
  refine ((integrable_inv_one_add_mul_sq hba).const_mul (a ^ 2)⁻¹).congr ?_
  filter_upwards with x
  have : a ^ 2 + (b * x) ^ 2 = a ^ 2 * (1 + (b / a * x) ^ 2) := by
    field_simp
  rw [this, mul_inv]

private lemma integral_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, (c ^ 2 + x ^ 2)⁻¹) = Real.pi / c := by
  have h : ∀ x : ℝ, (c ^ 2 + x ^ 2)⁻¹ = (c ^ 2)⁻¹ * (1 + (c⁻¹ * x) ^ 2)⁻¹ := by
    intro x
    have : c ^ 2 + x ^ 2 = c ^ 2 * (1 + (c⁻¹ * x) ^ 2) := by
      field_simp
    rw [this, mul_inv]
  simp_rw [h]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.2 hc)]
  field_simp

/-! ### The one-sided power-exponential function and its Fourier transform -/

/-- The one-sided function `s ↦ s ^ (n+1) exp (-a s)`, extended by zero to the negative axis. -/
private noncomputable def oneSided (n : ℕ) (a : ℝ) (s : ℝ) : ℂ :=
  ((max s 0 : ℝ) : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * ((max s 0 : ℝ) : ℂ)))

private lemma oneSided_of_nonpos (n : ℕ) (a : ℝ) {s : ℝ} (hs : s ≤ 0) : oneSided n a s = 0 := by
  rw [oneSided, max_eq_right hs]
  simp

private lemma oneSided_of_pos (n : ℕ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    oneSided n a s = (s : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * (s : ℂ))) := by
  rw [oneSided, max_eq_left hs.le]

private lemma continuous_oneSided (n : ℕ) (a : ℝ) : Continuous (oneSided n a) := by
  unfold oneSided
  fun_prop

private lemma integrable_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (oneSided n a) := by
  have hare : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  have hIoi : IntegrableOn (oneSided n a) (Ioi 0) := by
    refine (integrableOn_pow_mul_cexp hare (n + 1)).congr_fun ?_ measurableSet_Ioi
    intro s hs
    exact (oneSided_of_pos n a hs).symm
  have hIic : IntegrableOn (oneSided n a) (Iic 0) := by
    refine (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun ?_ measurableSet_Iic
    intro s hs
    exact (oneSided_of_nonpos n a hs).symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma fourier_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (oneSided n a) ξ
      = (((n + 1)! : ℕ) : ℂ) / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) := by
  have hW : (0 : ℝ) < ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by
    simpa using ha
  rw [Real.fourier_eq']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun x hx => ?_)]
  · refine Eq.trans (setIntegral_congr_fun (g := fun s : ℝ => (s : ℂ) ^ (n + 1)
        * Complex.exp (-(((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (s : ℂ))))
        measurableSet_Ioi ?_) (integral_pow_mul_cexp hW (n + 1))
    intro s hs
    dsimp only
    rw [smul_eq_mul, oneSided_of_pos n a hs, mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    ring
  · rw [oneSided_of_nonpos n a (not_lt.1 hx), smul_zero]

private lemma ofReal_le_norm_ofReal_add_mul_I {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have h := norm_ofReal_add_mul_I_sq a b
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I), sq_nonneg b]

private lemma integrable_fourier_oneSided (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (oneSided n a)) := by
  have hform : 𝓕 (oneSided n a) = fun ξ : ℝ => (((n + 1)! : ℕ) : ℂ)
      / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) :=
    funext (fourier_oneSided n ha)
  rw [hform]
  have hbd : Integrable (fun ξ : ℝ =>
      ((((n + 1)! : ℕ) : ℝ) / a ^ n) * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
    (integrable_inv_sq_add_mul_sq ha (by positivity)).const_mul _
  have hne : ∀ ξ : ℝ, ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2) ≠ 0 := by
    intro ξ
    refine pow_ne_zero _ fun h => ?_
    have h0 : ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re = 0 := by
      rw [h]; simp
    rw [show ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re = a by simp] at h0
    exact ha.ne' h0
  have hcont : Continuous (fun ξ : ℝ => (((n + 1)! : ℕ) : ℂ)
      / ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (n + 2)) := by
    simp only [div_eq_mul_inv]
    exact continuous_const.mul
      (((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).pow (n + 2)).inv₀ hne)
  refine Integrable.mono' hbd (Continuous.aestronglyMeasurable hcont) ?_
  filter_upwards with ξ
  have hWa : a ≤ ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ :=
    ofReal_le_norm_ofReal_add_mul_I ha _
  have hWsq : ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 2
      = a ^ 2 + (2 * Real.pi * ξ) ^ 2 := norm_ofReal_add_mul_I_sq a _
  have hq : (0 : ℝ) < a ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
  have hlow : a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)
      ≤ ‖(a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ (n + 2) := by
    rw [pow_add, ← hWsq]
    gcongr
  have h5 : (((n + 1)! : ℕ) : ℝ) / a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹
      = (((n + 1)! : ℕ) : ℝ) / (a ^ n * (a ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
    field_simp
  rw [norm_div, Complex.norm_natCast, norm_pow, h5]
  gcongr

/-- **The inverse-Laplace identity on a vertical line.** For `a > 0`, `t > 0` and `p = n + 2 ≥ 2`,
`(1 / 2 π) ∫_ℝ exp (i τ t) / (a + i τ) ^ p dτ = t ^ (p - 1) exp (-a t) / (p - 1)!`. -/
theorem integral_cexp_mul_I_div_pow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    (∫ τ : ℝ, Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
        / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))
      = (2 * Real.pi / (((n + 1)! : ℕ) : ℂ))
          * ((t : ℂ) ^ (n + 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := by
  have hfac : (0 : ℝ) < (((n + 1)! : ℕ) : ℝ) := by positivity
  have hfacC : (((n + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set G : ℝ → ℂ := fun τ => Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
      / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2) with hG
  have hinv : 𝓕⁻ (𝓕 (oneSided n a)) t = oneSided n a t :=
    (integrable_oneSided n ha).fourierInv_fourier_eq (integrable_fourier_oneSided n ha)
      (continuous_oneSided n a).continuousAt
  have h1 : 𝓕⁻ (𝓕 (oneSided n a)) t
      = (((n + 1)! : ℕ) : ℂ) * ∫ ξ : ℝ, G (2 * Real.pi * ξ) := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourier_oneSided n ha, smul_eq_mul, hG]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [mul_div_assoc', mul_div_assoc', mul_comm]
    congr 2
    push_cast
    ring_nf
  have h2 : (∫ ξ : ℝ, G (2 * Real.pi * ξ)) = (2 * Real.pi)⁻¹ • ∫ τ : ℝ, G τ := by
    rw [Measure.integral_comp_mul_left G (2 * Real.pi), abs_of_pos (inv_pos.2 hpi)]
  rw [h1, h2, oneSided_of_pos n a ht, Complex.real_smul] at hinv
  push_cast at hinv
  have hpi2 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rw [← hinv, ← mul_assoc, div_mul_cancel₀ _ hfacC, ← mul_assoc, mul_inv_cancel₀ hpi2, one_mul]

private lemma norm_div_pow_le {a : ℝ} (ha : 0 < a) (n : ℕ) {K : ℝ} (hK : 0 ≤ K) (τ : ℝ) :
    K / ‖(a : ℂ) + (τ : ℂ) * Complex.I‖ ^ (n + 2) ≤ K / a ^ n * (a ^ 2 + τ ^ 2)⁻¹ := by
  have hWa : a ≤ ‖(a : ℂ) + (τ : ℂ) * Complex.I‖ := ofReal_le_norm_ofReal_add_mul_I ha _
  have hWsq : ‖(a : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + τ ^ 2 :=
    norm_ofReal_add_mul_I_sq a _
  have hq : (0 : ℝ) < a ^ 2 + τ ^ 2 := by positivity
  have hlow : a ^ n * (a ^ 2 + τ ^ 2) ≤ ‖(a : ℂ) + (τ : ℂ) * Complex.I‖ ^ (n + 2) := by
    rw [pow_add, ← hWsq]
    gcongr
  have h5 : K / a ^ n * (a ^ 2 + τ ^ 2)⁻¹ = K / (a ^ n * (a ^ 2 + τ ^ 2)) := by
    field_simp
  rw [h5]
  gcongr

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => (c ^ 2 + x ^ 2)⁻¹) := by
  refine (integrable_inv_sq_add_mul_sq hc one_ne_zero).congr ?_
  filter_upwards with x
  rw [one_mul]

private lemma ne_zero_ofReal_add_mul_I_pow {a : ℝ} (ha : 0 < a) (n : ℕ) (τ : ℝ) :
    ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2) ≠ 0 := by
  refine pow_ne_zero _ fun hz => ?_
  have h0 : ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I).re = 0 := by rw [hz]; simp
  rw [show ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I).re = a by simp] at h0
  exact ha.ne' h0

private lemma continuous_cexp_mul_I (t : ℝ) :
    Continuous (fun τ : ℝ => Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

private lemma continuous_ofReal_add_mul_I_pow (a : ℝ) (n : ℕ) :
    Continuous (fun τ : ℝ => ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2)) :=
  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow (n + 2)

private lemma continuous_cexp_mul_inv_pow (C : ℂ) {a t : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (fun τ : ℝ => C * (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
      / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))) := by
  simp only [div_eq_mul_inv]
  exact continuous_const.mul ((continuous_cexp_mul_I t).mul
    ((continuous_ofReal_add_mul_I_pow a n).inv₀ (ne_zero_ofReal_add_mul_I_pow ha n)))

private lemma integrable_cexp_mul_inv_pow (C : ℂ) {a t : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun τ : ℝ => C * (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
      / ((a : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))) := by
  have hbd : Integrable (fun τ : ℝ => ‖C‖ / a ^ n * (a ^ 2 + τ ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq ha).const_mul _
  refine Integrable.mono' hbd
    (Continuous.aestronglyMeasurable (continuous_cexp_mul_inv_pow C ha n)) ?_
  · filter_upwards with τ
    rw [norm_mul, norm_div, Complex.norm_exp, norm_pow]
    have hre : (((τ * t : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one_div]
    exact norm_div_pow_le ha n (norm_nonneg C) τ

/-! ### Walsh multipliers -/

open BConvexAverage WalshPoissonSemigroup NoiseComplexTime HalfPlaneResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma resolvent_eq_sum (lam : ℂ) :
    resolvent ι Y lam = ∑ S : Finset ι, (lam + #S)⁻¹ • walshProjection ℂ Y S := rfl

private lemma numberOperator_eq_sum :
    numberOperator ι Y = ∑ S : Finset ι, (#S : ℂ) • walshProjection ℂ Y S := rfl

private lemma mul_sum_walshProjection (T : CubeFun ι Y →L[ℂ] CubeFun ι Y) (c d : Finset ι → ℂ)
    (hT : ∀ S : Finset ι, T * walshProjection ℂ Y S = c S • walshProjection ℂ Y S) :
    T * (∑ S : Finset ι, d S • walshProjection ℂ Y S)
      = ∑ S : Finset ι, (c S * d S) • walshProjection ℂ Y S := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_smul_comm, hT, smul_smul, mul_comm]

private lemma pow_mul_walshProjection (T : CubeFun ι Y →L[ℂ] CubeFun ι Y) (c : Finset ι → ℂ)
    (hT : ∀ S : Finset ι, T * walshProjection ℂ Y S = c S • walshProjection ℂ Y S) (n : ℕ)
    (S : Finset ι) : T ^ n * walshProjection ℂ Y S = c S ^ n • walshProjection ℂ Y S := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : T ^ (n + 1) * walshProjection ℂ Y S
        = T ^ n * (T * walshProjection ℂ Y S) := by
      rw [pow_succ, mul_assoc]
    rw [hsplit, hT, mul_smul_comm, ih, smul_smul]
    congr 1
    ring

private lemma pow_eq_sum_walshProjection (T : CubeFun ι Y →L[ℂ] CubeFun ι Y) (c : Finset ι → ℂ)
    (hT : ∀ S : Finset ι, T * walshProjection ℂ Y S = c S • walshProjection ℂ Y S) (n : ℕ) :
    T ^ n = ∑ S : Finset ι, c S ^ n • walshProjection ℂ Y S := by
  calc T ^ n = T ^ n * ∑ S : Finset ι, walshProjection ℂ Y S := by
        rw [sum_walshProjection, mul_one]
    _ = ∑ S : Finset ι, c S ^ n • walshProjection ℂ Y S := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun S _ => pow_mul_walshProjection T c hT n S

/-- The powers of the number operator times the powers of the resolvent form the Walsh multiplier
with symbol `|S| ^ n (λ + |S|)⁻¹ ^ p`. -/
theorem numberOperator_pow_mul_resolvent_pow_eq_sum (lam : ℂ) (n p : ℕ) :
    numberOperator ι Y ^ n * resolvent ι Y lam ^ p
      = ∑ S : Finset ι, ((#S : ℂ) ^ n * ((lam + #S)⁻¹) ^ p) • walshProjection ℂ Y S := by
  rw [pow_eq_sum_walshProjection (resolvent ι Y lam) (fun S => (lam + #S)⁻¹)
    (resolvent_mul_walshProjection lam) p]
  exact mul_sum_walshProjection _ (fun S => (#S : ℂ) ^ n) _
    (pow_mul_walshProjection _ _ numberOperator_mul_walshProjection n)

/-- The powers of the number operator times the operator at complex time form the Walsh
multiplier with symbol `|S| ^ n exp (-z |S|)`. -/
theorem numberOperator_pow_mul_noiseSemigroup_eq_sum (z : ℂ) (n : ℕ) :
    numberOperator ι Y ^ n * noiseSemigroup ι Y z
      = ∑ S : Finset ι, ((#S : ℂ) ^ n * Complex.exp (-z * #S)) • walshProjection ℂ Y S := by
  rw [noiseSemigroup_eq_sum]
  exact mul_sum_walshProjection _ (fun S => (#S : ℂ) ^ n) _
    (pow_mul_walshProjection _ _ numberOperator_mul_walshProjection n)

/-- The number operator commutes with its resolvent. -/
theorem commute_numberOperator_resolvent (lam : ℂ) :
    Commute (numberOperator ι Y) (resolvent ι Y lam) := by
  have h1 : numberOperator ι Y * resolvent ι Y lam
      = ∑ S : Finset ι, ((#S : ℂ) * (lam + #S)⁻¹) • walshProjection ℂ Y S := by
    rw [resolvent_eq_sum]
    exact mul_sum_walshProjection _ _ _ numberOperator_mul_walshProjection
  have h2 : resolvent ι Y lam * numberOperator ι Y
      = ∑ S : Finset ι, ((lam + #S)⁻¹ * (#S : ℂ)) • walshProjection ℂ Y S := by
    rw [numberOperator_eq_sum]
    exact mul_sum_walshProjection _ _ _ (resolvent_mul_walshProjection lam)
  show numberOperator ι Y * resolvent ι Y lam = resolvent ι Y lam * numberOperator ι Y
  rw [h1, h2]
  exact sum_congr rfl fun S _ => by rw [mul_comm]

/-- `A R λ = 1 - λ R λ`: the algebraic form of the first resolvent identity. -/
theorem numberOperator_mul_resolvent {lam : ℂ} (hlam : 0 < lam.re) :
    numberOperator ι Y * resolvent ι Y lam = 1 - lam • resolvent ι Y lam := by
  have h := add_numberOperator_mul_resolvent (ι := ι) (Y := Y) hlam
  rw [add_mul, smul_mul_assoc, one_mul] at h
  rw [← h]
  abel

private lemma norm_one_le_one : ‖(1 : CubeFun ι Y →L[ℂ] CubeFun ι Y)‖ ≤ 1 := by
  simpa [ContinuousLinearMap.one_def] using
    ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := CubeFun ι Y)

private lemma norm_pow_le_pow_norm (T : CubeFun ι Y →L[ℂ] CubeFun ι Y) (n : ℕ) :
    ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero => simpa using norm_one_le_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih le_rfl (norm_nonneg _) (by positivity))

/-- **The bound on `A ^ n R λ ^ (n + 2)`.** From the half-plane resolvent bound
`‖λ‖ ‖R λ‖ ≤ M`, and nothing else, `‖A ^ n R λ ^ (n+2)‖ ≤ (1 + M) ^ n M ^ 2 / ‖λ‖ ^ 2`. -/
theorem norm_numberOperator_pow_mul_resolvent_pow_le {M : ℝ}
    (h : ∀ lam : ℂ, 0 < lam.re → ‖lam‖ * ‖resolvent ι Y lam‖ ≤ M)
    {lam : ℂ} (hlam : 0 < lam.re) (n : ℕ) :
    ‖numberOperator ι Y ^ n * resolvent ι Y lam ^ (n + 2)‖
      ≤ (1 + M) ^ n * (M ^ 2 / ‖lam‖ ^ 2) := by
  have hlamn : 0 < ‖lam‖ := by
    refine norm_pos_iff.2 fun hz => ?_
    rw [hz] at hlam
    simp at hlam
  have hRle : ‖resolvent ι Y lam‖ ≤ M / ‖lam‖ := by
    rw [le_div_iff₀ hlamn, mul_comm]
    exact h lam hlam
  have hAR : ‖numberOperator ι Y * resolvent ι Y lam‖ ≤ 1 + M := by
    rw [numberOperator_mul_resolvent hlam]
    refine (norm_sub_le _ _).trans (add_le_add norm_one_le_one ?_)
    rw [norm_smul]
    exact h lam hlam
  have hsplit : numberOperator ι Y ^ n * resolvent ι Y lam ^ (n + 2)
      = (numberOperator ι Y * resolvent ι Y lam) ^ n * resolvent ι Y lam ^ 2 := by
    rw [(commute_numberOperator_resolvent (ι := ι) (Y := Y) lam).mul_pow, pow_add, mul_assoc]
  have hM1 : (0 : ℝ) ≤ 1 + M := le_trans (norm_nonneg _) hAR
  have hM0 : (0 : ℝ) ≤ M := le_trans (by positivity) (h lam hlam)
  rw [hsplit]
  calc ‖(numberOperator ι Y * resolvent ι Y lam) ^ n * resolvent ι Y lam ^ 2‖
      ≤ ‖numberOperator ι Y * resolvent ι Y lam‖ ^ n * ‖resolvent ι Y lam‖ ^ 2 :=
        (norm_mul_le _ _).trans
          (mul_le_mul (norm_pow_le_pow_norm _ n) (norm_pow_le_pow_norm _ 2)
            (by positivity) (by positivity))
    _ ≤ (1 + M) ^ n * (M / ‖lam‖) ^ 2 := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact pow_le_pow_left₀ (norm_nonneg _) hAR n
        · exact pow_le_pow_left₀ (norm_nonneg _) hRle 2
    _ = (1 + M) ^ n * (M ^ 2 / ‖lam‖ ^ 2) := by rw [div_pow]

/-! ### The Bromwich representation of `A ^ n P t` -/

private lemma bromwich_integrand_eq (σ t : ℝ) (b n : ℕ) (τ : ℝ) :
    Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
        * ((b : ℂ) ^ n * ((((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) + (b : ℂ))⁻¹) ^ (n + 2))
      = (Complex.exp ((σ : ℂ) * (t : ℂ)) * (b : ℂ) ^ n)
          * (Complex.exp (((τ * t : ℝ) : ℂ) * Complex.I)
            / (((σ + b : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2)) := by
  rw [show ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) + (b : ℂ)
      = ((σ + b : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [show ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ)
      = (σ : ℂ) * (t : ℂ) + ((τ * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_add, inv_pow, div_eq_mul_inv]
  ring

private lemma integrable_bromwich_scalar {σ : ℝ} (hσ : 0 < σ) (t : ℝ) (b n : ℕ) :
    Integrable (fun τ : ℝ => Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
        * ((b : ℂ) ^ n * ((((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) + (b : ℂ))⁻¹) ^ (n + 2))) := by
  have ha : (0 : ℝ) < σ + b := by positivity
  simp_rw [bromwich_integrand_eq]
  exact integrable_cexp_mul_inv_pow _ ha n

private lemma integral_bromwich_scalar {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (b n : ℕ) :
    (∫ τ : ℝ, Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
        * ((b : ℂ) ^ n * ((((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) + (b : ℂ))⁻¹) ^ (n + 2)))
      = ((2 * Real.pi * t ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) : ℝ) : ℂ)
          * ((b : ℂ) ^ n * Complex.exp (-(t : ℂ) * (b : ℂ))) := by
  have ha : (0 : ℝ) < σ + b := by positivity
  have hne : Complex.exp ((σ : ℂ) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hfacC : (((n + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  simp_rw [bromwich_integrand_eq]
  rw [integral_const_mul, integral_cexp_mul_I_div_pow ha ht n]
  have hsplit : Complex.exp (-(((σ + b : ℝ) : ℂ) * (t : ℂ)))
      = (Complex.exp ((σ : ℂ) * (t : ℂ)))⁻¹ * Complex.exp (-(t : ℂ) * (b : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  push_cast
  field_simp

section Complete

variable [CompleteSpace Y]

/-- **The Bromwich representation of `A ^ n P t`.** For `σ > 0` and `t > 0`,
`∫_ℝ exp (λ t) A ^ n R λ ^ (n+2) dτ = (2 π t ^ (n+1) / (n+1)!) A ^ n P t`, `λ = σ + i τ`. Each
Walsh level reduces to the scalar inverse-Laplace identity. -/
theorem integral_cexp_smul_numberOperator_pow_mul_resolvent_pow
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (n : ℕ) :
    (∫ τ : ℝ, Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
        • (numberOperator ι Y ^ n
            * resolvent ι Y ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2)))
      = ((2 * Real.pi * t ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) : ℝ) : ℂ)
          • (numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ)) := by
  have hstep : ∀ τ : ℝ, Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
      • (numberOperator ι Y ^ n
          * resolvent ι Y ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))
      = ∑ S : Finset ι, (Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
          * ((#S : ℂ) ^ n
            * ((((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) + (#S : ℂ))⁻¹) ^ (n + 2)))
          • walshProjection ℂ Y S := by
    intro τ
    rw [numberOperator_pow_mul_resolvent_pow_eq_sum, smul_sum]
    exact sum_congr rfl fun S _ => by rw [smul_smul]
  simp_rw [hstep]
  rw [integral_finsetSum (Finset.univ : Finset (Finset ι))
    (fun S _ => (integrable_bromwich_scalar hσ t #S n).smul_const (walshProjection ℂ Y S))]
  rw [numberOperator_pow_mul_noiseSemigroup_eq_sum, smul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [integral_smul_const, integral_bromwich_scalar hσ ht #S n, smul_smul]

/-- **The derivative bound.** From the half-plane resolvent bound `‖λ‖ ‖R λ‖ ≤ M` alone,
`‖A ^ n P t‖ ≤ (n+1)! e M ^ 2 (1 + M) ^ n / (2 t ^ n)` for every `t > 0`. The constant does not
depend on the number of coordinates or on the space. -/
theorem norm_numberOperator_pow_mul_noiseSemigroup_le {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ lam : ℂ, 0 < lam.re → ‖lam‖ * ‖resolvent ι Y lam‖ ≤ M)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ)‖
      ≤ (((n + 1)! : ℕ) : ℝ) * (Real.exp 1 * M ^ 2 / 2) * (1 + M) ^ n / t ^ n := by
  set σ : ℝ := 1 / t with hσdef
  have hσ : 0 < σ := by positivity
  have hσt : σ * t = 1 := by
    rw [hσdef]
    field_simp
  have hre : ∀ τ : ℝ, (0 : ℝ) < ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I).re := by
    intro τ
    simpa using hσ
  -- the pointwise bound on the integrand
  have hbound : ∀ τ : ℝ, ‖Complex.exp (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ))
      • (numberOperator ι Y ^ n
          * resolvent ι Y ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2))‖
      ≤ Real.exp 1 * ((1 + M) ^ n * M ^ 2) * (σ ^ 2 + τ ^ 2)⁻¹ := by
    intro τ
    have hns : ‖(σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + τ ^ 2 :=
      norm_ofReal_add_mul_I_sq σ τ
    have h1 := norm_numberOperator_pow_mul_resolvent_pow_le (ι := ι) (Y := Y) h (hre τ) n
    rw [hns] at h1
    rw [norm_smul, Complex.norm_exp]
    have h2 : (((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) * (t : ℂ)).re = 1 := by
      simp [Complex.mul_re, hσt]
    rw [h2]
    calc Real.exp 1 * ‖numberOperator ι Y ^ n
            * resolvent ι Y ((σ : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) ^ (n + 2)‖
        ≤ Real.exp 1 * ((1 + M) ^ n * (M ^ 2 / (σ ^ 2 + τ ^ 2))) := by
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp 1 * ((1 + M) ^ n * M ^ 2) * (σ ^ 2 + τ ^ 2)⁻¹ := by
          field_simp
  -- integrate
  have hint : Integrable (fun τ : ℝ =>
      Real.exp 1 * ((1 + M) ^ n * M ^ 2) * (σ ^ 2 + τ ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq hσ).const_mul _
  have hle := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)
  rw [integral_cexp_smul_numberOperator_pow_mul_resolvent_pow (ι := ι) (Y := Y) hσ ht n,
    integral_const_mul, integral_inv_sq_add_sq hσ, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * t ^ (n + 1)
      / (((n + 1)! : ℕ) : ℝ))] at hle
  have hpos : (0 : ℝ) < 2 * Real.pi * t ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by positivity
  rw [← le_div_iff₀' hpos] at hle
  refine hle.trans_eq ?_
  rw [hσdef, pow_succ]
  field_simp
  ring


/-! ### The Taylor series in imaginary time -/

private lemma hasSum_cexp (w : ℂ) : HasSum (fun n : ℕ => w ^ n / (n ! : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

private lemma sum_succ_mul_geometric_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) * θ ^ n ≤ 4 := by
  have hlt : ‖θ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hθ0]
    linarith
  have h6 : (0 : ℝ) < 1 - θ := by linarith
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * θ ^ n) (θ / (1 - θ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hlt
  have h2 : HasSum (fun n : ℕ => θ ^ n) (1 - θ)⁻¹ := hasSum_geometric_of_norm_lt_one hlt
  have h3 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * θ ^ n) (θ / (1 - θ) ^ 2 + (1 - θ)⁻¹) := by
    refine (h1.add h2).congr_fun fun n => ?_
    ring
  have h4 : ∑ n ∈ range N, ((n : ℝ) + 1) * θ ^ n ≤ θ / (1 - θ) ^ 2 + (1 - θ)⁻¹ :=
    sum_le_hasSum _ (fun i _ => by positivity) h3
  have h5 : θ / (1 - θ) ^ 2 + (1 - θ)⁻¹ ≤ 4 := by
    have heq : θ / (1 - θ) ^ 2 + (1 - θ)⁻¹ = 1 / (1 - θ) ^ 2 := by
      field_simp
      ring
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma tendsto_sum_of_tendsto {α : Type*} {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {f : α → ℕ → M} {a : α → M}
    (hall : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) (s : Finset α) :
    Tendsto (fun N => ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hall i).add ih

/-- **The sector bound, in rectangular coordinates.** From the half-plane resolvent bound
`‖λ‖ ‖R λ‖ ≤ M` alone, `‖P (t + i y)‖ ≤ 2 e M ^ 2` whenever `t > 0` and `2 (1 + M) |y| ≤ t`. -/
theorem norm_noiseSemigroup_add_mul_I_le {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ lam : ℂ, 0 < lam.re → ‖lam‖ * ‖resolvent ι Y lam‖ ≤ M)
    {t y : ℝ} (ht : 0 < t) (him : |y| * (2 * (1 + M)) ≤ t) :
    ‖noiseSemigroup ι Y ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 1 * M ^ 2 := by
  have hθ0 : (0 : ℝ) ≤ (1 + M) * |y| / t := by positivity
  have hθ : (1 + M) * |y| / t ≤ 1 / 2 := by
    rw [div_le_iff₀ ht]
    nlinarith [abs_nonneg y]
  set F : ℕ → (CubeFun ι Y →L[ℂ] CubeFun ι Y) := fun N =>
    ∑ n ∈ range N, ((-(y : ℂ) * Complex.I) ^ n / (n ! : ℂ))
      • (numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ)) with hFdef
  have hFsum : ∀ N : ℕ, F N = ∑ S : Finset ι,
      ((∑ n ∈ range N, (-(y : ℂ) * Complex.I * (#S : ℂ)) ^ n / (n ! : ℂ))
        * Complex.exp (-(t : ℂ) * (#S : ℂ))) • walshProjection ℂ Y S := by
    intro N
    simp only [hFdef, numberOperator_pow_mul_noiseSemigroup_eq_sum, smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_pow]
    ring
  have hlim : Tendsto F atTop
      (𝓝 (noiseSemigroup ι Y ((t : ℂ) + (y : ℂ) * Complex.I))) := by
    have hcoef : ∀ S : Finset ι, Tendsto (fun N : ℕ =>
        (∑ n ∈ range N, (-(y : ℂ) * Complex.I * (#S : ℂ)) ^ n / (n ! : ℂ))
          * Complex.exp (-(t : ℂ) * (#S : ℂ))) atTop
        (𝓝 (Complex.exp (-((t : ℂ) + (y : ℂ) * Complex.I) * (#S : ℂ)))) := by
      intro S
      have hval : Complex.exp (-(y : ℂ) * Complex.I * (#S : ℂ))
          * Complex.exp (-(t : ℂ) * (#S : ℂ))
          = Complex.exp (-((t : ℂ) + (y : ℂ) * Complex.I) * (#S : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [← hval]
      exact ((hasSum_cexp (-(y : ℂ) * Complex.I * (#S : ℂ))).tendsto_sum_nat).mul_const _
    have hgoal := tendsto_sum_of_tendsto
      (f := fun (S : Finset ι) (N : ℕ) =>
        ((∑ n ∈ range N, (-(y : ℂ) * Complex.I * (#S : ℂ)) ^ n / (n ! : ℂ))
          * Complex.exp (-(t : ℂ) * (#S : ℂ))) • walshProjection ℂ Y S)
      (a := fun S : Finset ι =>
        Complex.exp (-((t : ℂ) + (y : ℂ) * Complex.I) * (#S : ℂ)) • walshProjection ℂ Y S)
      (fun S => (hcoef S).smul_const _) Finset.univ
    rw [← noiseSemigroup_eq_sum] at hgoal
    exact (Filter.Tendsto.congr (fun N => (hFsum N).symm) hgoal)
  have hnorm : ∀ N : ℕ, ‖F N‖ ≤ 2 * Real.exp 1 * M ^ 2 := by
    intro N
    have hterm : ∀ n ∈ range N,
        ‖((-(y : ℂ) * Complex.I) ^ n / (n ! : ℂ))
          • (numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ))‖
        ≤ Real.exp 1 * M ^ 2 / 2 * (((n : ℝ) + 1) * ((1 + M) * |y| / t) ^ n) := by
      intro n _
      have hy : ‖-(y : ℂ) * Complex.I‖ = |y| := by
        rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast, hy]
      have hA := norm_numberOperator_pow_mul_noiseSemigroup_le (ι := ι) (Y := Y) hM h n ht
      calc |y| ^ n / ((n ! : ℕ) : ℝ)
            * ‖numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ)‖
          ≤ |y| ^ n / ((n ! : ℕ) : ℝ) * ((((n + 1)! : ℕ) : ℝ) * (Real.exp 1 * M ^ 2 / 2)
              * (1 + M) ^ n / t ^ n) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ = Real.exp 1 * M ^ 2 / 2 * (((n : ℝ) + 1) * ((1 + M) * |y| / t) ^ n) := by
            have hn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos n).ne'
            have htn : (t : ℝ) ^ n ≠ 0 := by positivity
            rw [Nat.factorial_succ, div_pow, mul_pow]
            push_cast
            field_simp
    calc ‖F N‖ ≤ ∑ n ∈ range N, ‖((-(y : ℂ) * Complex.I) ^ n / (n ! : ℂ))
            • (numberOperator ι Y ^ n * noiseSemigroup ι Y (t : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range N,
            Real.exp 1 * M ^ 2 / 2 * (((n : ℝ) + 1) * ((1 + M) * |y| / t) ^ n) :=
          Finset.sum_le_sum hterm
      _ = Real.exp 1 * M ^ 2 / 2 * ∑ n ∈ range N, (((n : ℝ) + 1) * ((1 + M) * |y| / t) ^ n) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp 1 * M ^ 2 / 2 * 4 :=
          mul_le_mul_of_nonneg_left (sum_succ_mul_geometric_le hθ0 hθ N) (by positivity)
      _ = 2 * Real.exp 1 * M ^ 2 := by ring
  exact le_of_tendsto hlim.norm (Filter.Eventually.of_forall hnorm)


/-! ### The sector, with explicit angle and constant -/

/-- The sector half-angle `φ₀ = arctan (1 / (2 (1 + M)))` attached to a half-plane resolvent
bound `M`. -/
noncomputable def sectorAngle (M : ℝ) : ℝ := Real.arctan (1 / (2 * (1 + M)))

/-- The sector constant `M_* = 2 e M ^ 2` attached to a half-plane resolvent bound `M`. -/
noncomputable def sectorConstant (M : ℝ) : ℝ := 2 * Real.exp 1 * M ^ 2

@[simp] theorem tan_sectorAngle (M : ℝ) : Real.tan (sectorAngle M) = 1 / (2 * (1 + M)) :=
  Real.tan_arctan _

theorem sectorAngle_pos {M : ℝ} (hM : 0 ≤ M) : 0 < sectorAngle M :=
  Real.arctan_pos.2 (by positivity)

theorem sectorAngle_lt_pi_div_two (M : ℝ) : sectorAngle M < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- **The sector bound.** From the half-plane resolvent bound `‖λ‖ ‖R λ‖ ≤ M` alone,
`‖P z‖ ≤ 2 e M ^ 2` on the closed sector `|Im z| ≤ tan φ₀ · Re z`, `φ₀ = arctan (1/(2(1+M)))`. -/
theorem norm_noiseSemigroup_le_of_resolvent_bound {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ lam : ℂ, 0 < lam.re → ‖lam‖ * ‖resolvent ι Y lam‖ ≤ M)
    {z : ℂ} (hz : 0 < z.re) (him : |z.im| ≤ Real.tan (sectorAngle M) * z.re) :
    ‖noiseSemigroup ι Y z‖ ≤ sectorConstant M := by
  have hpos : (0 : ℝ) < 2 * (1 + M) := by linarith
  rw [tan_sectorAngle, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos] at him
  have hzz : z = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := (Complex.re_add_im z).symm
  rw [hzz, sectorConstant]
  exact norm_noiseSemigroup_add_mul_I_le hM h hz him

/-- **The sector bound from the one-point inverse bound.** If `‖(1 + P t)⁻¹‖ ≤ K₀` for all
`t > 0`, then `‖P z‖ ≤ 2 e M ^ 2` on the sector of half-angle `arctan (1/(2(1+M)))`,
`M = 1 + 2 π K₀`. -/
theorem norm_noiseSemigroup_le_of_inverse_bound {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hinv : ∀ t : ℝ, 0 < t → ‖Ring.inverse (1 + walshPoisson ℂ ι Y t)‖ ≤ K₀)
    {z : ℂ} (hz : 0 < z.re)
    (him : |z.im| ≤ Real.tan (sectorAngle (1 + 2 * Real.pi * K₀)) * z.re) :
    ‖noiseSemigroup ι Y z‖ ≤ sectorConstant (1 + 2 * Real.pi * K₀) := by
  refine norm_noiseSemigroup_le_of_resolvent_bound ?_
    (fun lam hlam => norm_mul_norm_resolvent_le hK₀ hinv hlam) hz him
  positivity

/-! ### The explicit constants for a B-convex space -/

/-- The sector half-angle of a space that is B-convex with parameters `(k, η)`:
`φ₀ = arctan (1 / (2 (1 + M)))` with `M = 1 + 2 π k 2 ^ k / averageDefect k η`. -/
noncomputable def bConvexSectorAngle (k : ℕ) (η : ℝ) : ℝ :=
  sectorAngle (halfPlaneResolventBound k η)

/-- The sector constant of a space that is B-convex with parameters `(k, η)`:
`M_* = 2 e M ^ 2` with `M = 1 + 2 π k 2 ^ k / averageDefect k η`. -/
noncomputable def bConvexSectorConstant (k : ℕ) (η : ℝ) : ℝ :=
  sectorConstant (halfPlaneResolventBound k η)

theorem bConvexSectorAngle_pos {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    0 < bConvexSectorAngle k η :=
  sectorAngle_pos (le_trans zero_le_one (one_le_halfPlaneResolventBound hk hη))

theorem bConvexSectorAngle_lt_pi_div_two (k : ℕ) (η : ℝ) :
    bConvexSectorAngle k η < Real.pi / 2 :=
  sectorAngle_lt_pi_div_two _

theorem bConvexSectorConstant_pos {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    0 < bConvexSectorConstant k η := by
  have h := one_le_halfPlaneResolventBound (η := η) hk hη
  have : (0 : ℝ) < halfPlaneResolventBound k η := lt_of_lt_of_le zero_lt_one h
  rw [bConvexSectorConstant, sectorConstant]
  positivity

/-- **The sector bound for a B-convex space, with explicit constants.** If `Y` is B-convex with
parameters `(k, η)`, `k ≥ 1`, `η > 0`, then the operator at complex time satisfies
`‖P z‖ ≤ 2 e M ^ 2` on the closed sector `|Im z| ≤ tan φ₀ · Re z`, with
`φ₀ = arctan (1 / (2 (1 + M)))` and `M = 1 + 2 π k 2 ^ k / averageDefect k η`. Both the angle and
the constant depend only on `(k, η)`: not on the number of coordinates `ι` and not on `Y`. -/
theorem norm_noiseSemigroup_le_of_isBConvexWith {k : ℕ} {η : ℝ} (hX : IsBConvexWith Y k η)
    (hk : 0 < k) (hη : 0 < η) {z : ℂ} (hz : 0 < z.re)
    (him : |z.im| ≤ Real.tan (bConvexSectorAngle k η) * z.re) :
    ‖noiseSemigroup ι Y z‖ ≤ bConvexSectorConstant k η :=
  norm_noiseSemigroup_le_of_resolvent_bound
    (le_trans zero_le_one (one_le_halfPlaneResolventBound hk hη))
    (fun _lam hlam => norm_mul_norm_resolvent_le_of_isBConvexWith hX hk hη hlam) hz him

/-- **The sector bound in the form required by the first-chaos isolation step.** This is literally
the hypothesis `hbound` of `FirstChaosIsolation.norm_rademacherProjection_le_of_sectorBound`, for
the cube of dimension `m`, with `φ₀ = bConvexSectorAngle k η` and `M = bConvexSectorConstant k η`;
together with `bConvexSectorAngle_pos` and `bConvexSectorAngle_lt_pi_div_two` it discharges that
hypothesis completely and unconditionally. -/
theorem sectorBound_of_isBConvexWith {k : ℕ} {η : ℝ} (hX : IsBConvexWith Y k η)
    (hk : 0 < k) (hη : 0 < η) (m : ℕ) :
    ∀ z : ℂ, 0 < z.re → |z.im| ≤ Real.tan (bConvexSectorAngle k η) * z.re →
      ‖noiseSemigroup (Fin m) Y z‖ ≤ bConvexSectorConstant k η :=
  fun _z hz him => norm_noiseSemigroup_le_of_isBConvexWith hX hk hη hz him

end Complete

end CosineNormGapAndPisier.SectorBound
