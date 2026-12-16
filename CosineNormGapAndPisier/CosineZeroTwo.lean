/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import CosineNormGapAndPisier.CosineBoundedGenerator

/-!
# The zero-two law for cosine functions

Let `C : ℝ → A` be a cosine function with values in a real (in particular, a complex) normed algebra
`A`: `C 0 = 1` and `C (t + s) + C (t - s) = 2 C(t) C(s)`. No continuity, measurability, or
completeness is assumed for the norm-gap and convergence laws, and the unit is not required to have
norm one.

* Local law: in any real normed algebra `A`, `limsup_{t → 0+} ‖C t - 1‖ < 2` if and only if
  `C t → 1` in norm as `t → 0`. When `A` is complete (a Banach algebra), `C t = ∑ t^{2n} aⁿ / (2n)!`
  for a unique `a` in `A`, and an operator cosine function on a Banach space has an everywhere
  defined bounded generator (for an incomplete normed algebra `A`, pushing `C` to
  `completionCosine C` yields the generator in `UniformSpace.Completion A`).
* Global law: in any real normed algebra `A`, `sup_t ‖C t - 1‖ < 2` if and only if `C` is the
  constant function `1`.
* Gap theorem for one element: for `q < 2` there are `L ≥ 1`, `N` and `r < 1`, depending only
  on `q`, such that in every real normed algebra `‖T_n(a) - 1‖ ≤ q` for `1 ≤ n ≤ N` implies
  `‖T_L(a) - 1‖ ≤ r`. Here `T_n` is the Chebyshev polynomial of the first kind. If the hypothesis
  holds for all `n ≥ 1`, then `T_L(a) = 1`.

## Method

1. Scalars. By Dirichlet's approximation theorem a real number `x` has a multiple `k x`, `k ≤ M`,
   close to `2πℤ`. If no multiple of `x` is close to `π`, then `k x` is very close to `2πℤ`, and so
   is `M! x`. With a bound for the imaginary part of the angle this gives `L` and `N` such that
   `|T_n(z) - 1| ≤ q` for `1 ≤ n ≤ N` implies `|T_L(z) - 1| ≤ 1/4` for complex `z`.
2. Spectrum and completion. The spectral mapping theorem and the spectral radius formula give
   `‖(1 - T_L(a))ᵏ‖ ≤ K 2⁻ᵏ` in complex Banach algebras. A real Banach algebra `B` acts on the
   complex Banach space of real-linear maps `ℂ → B`, and an arbitrary real normed algebra `A` embeds
   isometrically as a subalgebra of its uniform completion `UniformSpace.Completion A` (avoiding
   ultrapowers).
3. Square root. If `e = 1 - T_L(a)`, then `4e - 2e² = 1 - T_{2L}(a)` has norm at most `q`. The
   iteration `u ↦ (2e - e² + u²)/2` starting from `0` stays in a ball of radius `r = 1 - √(1 - q/2)`
   and, by step 2, converges to `e`. Hence `‖e‖ ≤ r < 1`.
4. The duplication formula then gives convergence to zero.
-/

namespace CosineNormGapAndPisier.CosineZeroTwo

open CosineNormGapAndPisier.CosineFunction CosineNormGapAndPisier.CosineBoundedGenerator
open Filter Topology Polynomial UniformSpace
open scoped Nat

universe u

/-! ### Angles whose multiples avoid a neighbourhood of `π` -/

/-- If the cosines of the first `N` multiples of an angle `x` stay above `-c > -1`, then a fixed
multiple `L * x` is within `η` of `2πℤ`; the integers `L` and `N` depend only on `c` and `η`. -/
theorem exists_angle_index {c η : ℝ} (hc : c < 1) (hη : 0 < η) :
    ∃ L N : ℕ, 0 < L ∧ ∀ x : ℝ, (∀ n : ℕ, 0 < n → n ≤ N → -c ≤ Real.cos (n * x)) →
      ∃ j : ℤ, |L * x - j * (2 * Real.pi)| ≤ η := by
  have hπ := Real.pi_pos
  have hev : ∀ᶠ θ in 𝓝 Real.pi, Real.cos θ < -c :=
    (Real.continuous_cos.tendsto Real.pi).eventually (gt_mem_nhds (by simpa using hc))
  obtain ⟨δ, hδ, hcos⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  set M : ℕ := M₀ + 1 with hM
  have hL : 0 < M ! := Nat.factorial_pos M
  have hLr : (0 : ℝ) < (M ! : ℝ) := by exact_mod_cast hL
  set η' : ℝ := η / M ! with hη'
  have hη'0 : 0 < η' := by positivity
  refine ⟨M !, ⌈Real.pi / η'⌉₊ * M, hL, fun x hx => ?_⟩
  obtain ⟨j, k, hk0, hkM, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (x / (2 * Real.pi)) (Nat.succ_pos M₀)
  lift k to ℕ using hk0.le
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hkM' : k ≤ M := by exact_mod_cast hkM
  set y : ℝ := k * x - j * (2 * Real.pi) with hy
  have hyb : |y| ≤ 2 * Real.pi / ((M₀ : ℝ) + 2) := by
    have h1 : y = 2 * Real.pi * ((k : ℤ) * (x / (2 * Real.pi)) - j) := by
      rw [hy]; push_cast; field_simp
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_eq_mul_one_div (2 * Real.pi) ((M₀ : ℝ) + 2)]
    refine mul_le_mul_of_nonneg_left (hjk.trans (le_of_eq ?_)) (by positivity)
    push_cast; ring
  have hyπ : |y| ≤ Real.pi := by
    refine hyb.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg M₀ : (0 : ℝ) ≤ M₀)]
  have hyδ : |y| < δ := by
    refine hyb.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hM₀
    nlinarith
  have hysmall : |y| < η' := by
    by_contra! hge
    have hy0 : 0 < |y| := hη'0.trans_le hge
    set m : ℕ := ⌊Real.pi / |y|⌋₊ with hm
    have hm1 : (m : ℝ) * |y| ≤ Real.pi :=
      (le_div_iff₀ hy0).1 (Nat.floor_le (by positivity))
    have hm2 : Real.pi < ((m : ℝ) + 1) * |y| :=
      (div_lt_iff₀ hy0).1 (Nat.lt_floor_add_one _)
    have hm0 : 0 < m := Nat.floor_pos.2 ((one_le_div hy0).2 hyπ)
    have hmN : m ≤ ⌈Real.pi / η'⌉₊ := by
      refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
      exact div_le_div_of_nonneg_left hπ.le hη'0 hge
    have h1 := hx (m * k) (Nat.mul_pos hm0 hk0') (Nat.mul_le_mul hmN hkM')
    have h2 : Real.cos ((m * k : ℕ) * x) = Real.cos (m * |y|) := by
      have : ((m * k : ℕ) : ℝ) * x = m * y + ((m * j : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hy]; push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, Nat.abs_cast]
    have h3 : Real.cos (m * |y|) < -c := by
      apply hcos
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith
    rw [h2] at h1
    exact absurd h1 (not_le.2 h3)
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hk0' hkM'
  have hdle : d ≤ M ! := by
    rw [hd]; exact Nat.le_mul_of_pos_left d hk0'
  refine ⟨d * j, ?_⟩
  have h1 : (M ! : ℝ) * x - ((d * j : ℤ) : ℝ) * (2 * Real.pi) = d * y := by
    rw [hd, hy]; push_cast; ring
  rw [h1, abs_mul, Nat.abs_cast]
  calc (d : ℝ) * |y| ≤ (M ! : ℝ) * η' := by
        have : (d : ℝ) ≤ M ! := by exact_mod_cast hdle
        gcongr
    _ = η := by rw [hη']; field_simp

private theorem cos_re_im (x y : ℝ) :
    (Complex.cos (x + y * Complex.I)).re = Real.cos x * Real.cosh y ∧
    (Complex.cos (x + y * Complex.I)).im = -(Real.sin x * Real.sinh y) := by
  have h : Complex.cos (x + y * Complex.I) = ((Real.cos x * Real.cosh y : ℝ) : ℂ) -
      ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I]; push_cast; ring
  rw [h]
  constructor
  · rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]; simp
  · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im]; simp

private theorem abs_sinh_le_norm_cos (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.cos (x + y * Complex.I)‖ := by
  obtain ⟨h1, h2⟩ := cos_re_im x y
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
  nlinarith [Real.cosh_sq y, Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x),
    mul_nonneg (sq_nonneg (Real.cos x)) (sq_nonneg (Real.sinh y))]

/-- Scalar form of the zero-two law. For `q < 2` and `ε > 0` there are `L` and `N` such that
every complex number `z` with `‖T_n(z) - 1‖ ≤ q` for `1 ≤ n ≤ N` satisfies `‖T_L(z) - 1‖ ≤ ε`. -/
theorem exists_scalar_index {q ε : ℝ} (hq : q < 2) (hε : 0 < ε) :
    ∃ L N : ℕ, 0 < L ∧ 2 * L ≤ N ∧ ∀ z : ℂ,
      (∀ n : ℕ, 0 < n → n ≤ N → ‖(Chebyshev.T ℂ n).eval z - 1‖ ≤ q) →
        ‖(Chebyshev.T ℂ L).eval z - 1‖ ≤ ε := by
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖Complex.cos w - 1‖ < ε := by
    have : Tendsto (fun w : ℂ => ‖Complex.cos w - 1‖) (𝓝 0) (𝓝 0) := by
      have h := ((Complex.continuous_cos.sub (continuous_const (y := (1 : ℂ)))).norm).tendsto 0
      simpa using h
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hcos⟩ := Metric.eventually_nhds_iff.1 hev
  have hc : max (q - 1) 0 < 1 := max_lt (by linarith) one_pos
  obtain ⟨L, N₁, hL, hang⟩ := exists_angle_index hc (by positivity : 0 < ρ / 4)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 * L / ρ)
  refine ⟨L, N₁ + 2 * L + N₂, hL, by omega, fun z hz => ?_⟩
  set N : ℕ := N₁ + 2 * L + N₂ with hN
  obtain ⟨ζ, rfl⟩ := Complex.cos_surjective z
  have hform : ∀ n : ℕ, (Chebyshev.T ℂ n).eval (Complex.cos ζ) =
      Complex.cos (((n * ζ.re : ℝ) : ℂ) + ((n * ζ.im : ℝ) : ℂ) * Complex.I) := by
    intro n
    have h := Polynomial.Chebyshev.T_complex_cos ζ n
    rw [h]
    congr 1
    conv_lhs => rw [← Complex.re_add_im ζ]
    push_cast; ring
  obtain ⟨j, hj⟩ := hang ζ.re (by
    intro n hn hnN
    have h := hz n hn (by omega)
    rw [hform] at h
    have h' := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re, Complex.one_re, (cos_re_im _ _).1] at h'
    have h1 := (abs_le.1 h').1
    have h2 := Real.one_le_cosh (n * ζ.im)
    rcases le_total 0 (Real.cos (n * ζ.re)) with h0 | h0
    · linarith [le_max_right (q - 1) 0]
    · nlinarith [le_max_left (q - 1) 0])
  have hNpos : 0 < N := by omega
  have him : N * |ζ.im| ≤ 3 := by
    have h := hz N hNpos le_rfl
    rw [hform] at h
    have h1 := abs_sinh_le_norm_cos (N * ζ.re) (N * ζ.im)
    have h2 : ‖Complex.cos (((N * ζ.re : ℝ) : ℂ) + ((N * ζ.im : ℝ) : ℂ) * Complex.I)‖ ≤ 3 := by
      have := norm_add_le (Complex.cos (((N * ζ.re : ℝ) : ℂ) +
        ((N * ζ.im : ℝ) : ℂ) * Complex.I) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    have h3 : N * |ζ.im| = |N * ζ.im| := by rw [abs_mul, Nat.abs_cast]
    rw [h3]
    have h4 := Real.self_le_sinh_iff.2 (abs_nonneg (N * ζ.im))
    rw [← Real.abs_sinh] at h4
    exact h4.trans (h1.trans h2)
  have hper : (Chebyshev.T ℂ L).eval (Complex.cos ζ) =
      Complex.cos (L * ζ - j * (2 * Real.pi)) := by
    rw [Complex.cos_sub_int_mul_two_pi]
    exact_mod_cast Polynomial.Chebyshev.T_complex_cos ζ L
  rw [hper]
  refine (hcos ?_).le
  rw [dist_zero_right]
  have hLim : L * |ζ.im| ≤ ρ / 4 := by
    have hNr : (N₂ : ℝ) ≤ N := by exact_mod_cast (by omega : N₂ ≤ N)
    have hb : 12 * L / ρ < N := hN₂.trans_le hNr
    rw [div_lt_iff₀ hρ] at hb
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    by_contra! hcon
    nlinarith [mul_le_mul_of_nonneg_left him hL0, mul_lt_mul_of_pos_left hcon hN0]
  have hre : (L * ζ - j * (2 * Real.pi) : ℂ).re = L * ζ.re - j * (2 * Real.pi) := by simp
  have himm : (L * ζ - j * (2 * Real.pi) : ℂ).im = L * ζ.im := by simp
  calc ‖(L * ζ - j * (2 * Real.pi) : ℂ)‖ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ρ / 4 + ρ / 4 := by
        rw [hre, himm, abs_mul, Nat.abs_cast]
        exact add_le_add hj hLim
    _ < ρ := by linarith

/-! ### Passage from scalars to Banach algebras -/

section ComplexAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem norm_le_of_mem_spectrum {a : A} {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ‖z‖ ≤ ‖a‖ := by
  have h1 : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ a) => (‖k‖₊ : ENNReal)) z hz
  rw [spectrum.spectralRadius_eq_gelfandRadius] at h1
  have h2 := h1.trans (ENNReal.ofReal_le_ofReal (gelfandRadius_le_norm a))
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg a)).1 h2

private theorem exists_pow_bound_of_gelfandRadius_lt {B : Type*} [NormedRing B] {e : B}
    (he : gelfandRadius e < 1 / 2) : ∃ K : ℝ, ∀ k : ℕ, ‖e ^ k‖ ≤ K * (1 / 2) ^ k := by
  have hev : ∀ᶠ k : ℕ in atTop, ‖e ^ k‖ ^ (k : ℝ)⁻¹ < 1 / 2 :=
    (tendsto_gelfandRadius e).eventually (gt_mem_nhds he)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), ‖e ^ k‖ * 2 ^ k, fun k => ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖e ^ k‖ * 2 ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  rcases lt_or_ge N k with hk | hk
  · have h1 := hN k hk.le
    have hk0 : k ≠ 0 := by omega
    have h2 : ‖e ^ k‖ ≤ (1 / 2) ^ k := by
      have h3 := pow_le_pow_left₀ (by positivity) h1.le k
      rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hk0] at h3
    refine h2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · have h1 : ‖e ^ k‖ * 2 ^ k ≤ ∑ k ∈ Finset.range (N + 1), ‖e ^ k‖ * 2 ^ k :=
      Finset.single_le_sum (f := fun k => ‖e ^ k‖ * 2 ^ k) (fun _ _ => by positivity)
        (Finset.mem_range.2 (by omega))
    calc ‖e ^ k‖ = (‖e ^ k‖ * 2 ^ k) * (1 / 2) ^ k := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr; linarith

omit [CompleteSpace A] in
private theorem aeval_T_int (a : A) (n : ℤ) :
    aeval a (Chebyshev.T ℤ n) = aeval a (Chebyshev.T ℂ n) := by
  rw [← Chebyshev.map_T (algebraMap ℤ ℂ) n, aeval_map_algebraMap]

private theorem pow_bound_complex {q : ℝ} {L N : ℕ}
    (hs : ∀ z : ℂ, (∀ n : ℕ, 0 < n → n ≤ N → ‖(Chebyshev.T ℂ n).eval z - 1‖ ≤ q) →
      ‖(Chebyshev.T ℂ L).eval z - 1‖ ≤ 1 / 4)
    (a : A) (ha : ∀ n : ℕ, 0 < n → n ≤ N → ‖aeval a (Chebyshev.T ℤ n) - 1‖ ≤ q) :
    ∃ K : ℝ, ∀ k : ℕ, ‖(1 - aeval a (Chebyshev.T ℤ L)) ^ k‖ ≤ K * (1 / 2) ^ k := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, fun k => by rw [Subsingleton.elim ((1 - aeval a (Chebyshev.T ℤ L)) ^ k) 0]; simp⟩
  apply exists_pow_bound_of_gelfandRadius_lt
  have hpoly : ∀ n : ℕ, aeval a (Chebyshev.T ℤ n) - 1 = aeval a (Chebyshev.T ℂ n - 1) := by
    intro n; rw [aeval_T_int]; simp
  have hrad : spectralRadius ℂ (aeval a (Chebyshev.T ℤ L) - 1) < ((1 / 2 : NNReal) : ENNReal) := by
    refine spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ => ?_
    rw [hpoly, spectrum.map_polynomial_aeval] at hμ
    obtain ⟨z, hz, rfl⟩ := hμ
    have h := hs z fun n hn hnN => by
      refine le_trans ?_ (ha n hn hnN)
      apply norm_le_of_mem_spectrum
      rw [hpoly, spectrum.map_polynomial_aeval]
      exact ⟨z, hz, by simp⟩
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    have h' : ‖eval z (Chebyshev.T ℂ L - 1)‖ ≤ 1 / 4 := by simpa using h
    refine h'.trans_lt ?_
    norm_num
  rw [spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_lt_coe_iff (gelfandRadius_nonneg _)] at hrad
  rw [← neg_sub, gelfandRadius_neg]
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hrad

end ComplexAlgebra

/-! ### Real normed algebras act on a complex Banach space via their completion -/

section RealAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private noncomputable instance : NormedAlgebra ℝ (Completion A) :=
  { (inferInstance : Algebra ℝ (Completion A)) with
    norm_smul_le := fun r x => norm_smul_le r x }

/-- The real-linear maps `ℂ → Completion A`, viewed as a complex Banach space through the domain. -/
private def RealHom (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : Type _ :=
  ℂ →L[ℝ] Completion A

private noncomputable instance : NormedAddCommGroup (RealHom A) :=
  inferInstanceAs (NormedAddCommGroup (ℂ →L[ℝ] Completion A))

private instance : CompleteSpace (RealHom A) :=
  inferInstanceAs (CompleteSpace (ℂ →L[ℝ] Completion A))

private noncomputable instance : NormedSpace ℂ (RealHom A) where
  smul z f := ContinuousLinearMap.comp (show ℂ →L[ℝ] Completion A from f)
    (ContinuousLinearMap.mul ℝ ℂ z)
  one_smul f := ContinuousLinearMap.ext fun w =>
    congrArg (show ℂ →L[ℝ] Completion A from f) (one_mul w)
  mul_smul y z f := ContinuousLinearMap.ext fun w =>
    congrArg (show ℂ →L[ℝ] Completion A from f) (show y * z * w = z * (y * w) by ring)
  smul_zero _ := ContinuousLinearMap.ext fun _ => rfl
  smul_add _ _ _ := ContinuousLinearMap.ext fun _ => rfl
  add_smul y z f := ContinuousLinearMap.ext fun w =>
    (congrArg (show ℂ →L[ℝ] Completion A from f) (add_mul y z w)).trans (map_add _ _ _)
  zero_smul f := ContinuousLinearMap.ext fun w =>
    (congrArg (show ℂ →L[ℝ] Completion A from f) (zero_mul w)).trans (map_zero _)
  norm_smul_le z f := by
    refine (ContinuousLinearMap.opNorm_comp_le (show ℂ →L[ℝ] Completion A from f)
      (ContinuousLinearMap.mul ℝ ℂ z)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ z)
      (norm_nonneg _)

/-- Left multiplication by `(a : Completion A)` as a ring homomorphism from `A` into the complex
Banach algebra of bounded `ℂ`-linear operators on `RealHom A`. -/
private noncomputable def leftMul : A →+* (RealHom A →L[ℂ] RealHom A) where
  toFun a := LinearMap.mkContinuous
    { toFun := fun f => ContinuousLinearMap.comp
        (ContinuousLinearMap.mul ℝ (Completion A) (a : Completion A))
        (show ℂ →L[ℝ] Completion A from f)
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => mul_add (a : Completion A) _ _
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl } ‖a‖
    (fun f => (ContinuousLinearMap.opNorm_comp_le
      (ContinuousLinearMap.mul ℝ (Completion A) (a : Completion A))
      (show ℂ →L[ℝ] Completion A from f)).trans (by
        rw [← Completion.norm_coe a]
        exact mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_mul_apply_le ℝ (Completion A) (a : Completion A))
          (norm_nonneg _)))
  map_one' := ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun w => by
    change ((1 : A) : Completion A) * (show ℂ →L[ℝ] Completion A from f) w =
      (show ℂ →L[ℝ] Completion A from f) w
    rw [Completion.coe_one, one_mul]
  map_mul' a b := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by
    change ((a * b : A) : Completion A) * _ = (a : Completion A) * ((b : Completion A) * _)
    rw [Completion.coe_mul, mul_assoc]
  map_zero' := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by
    change ((0 : A) : Completion A) * _ = 0
    simp
  map_add' a b := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => by
    change ((a + b : A) : Completion A) * _ = (a : Completion A) * _ + (b : Completion A) * _
    rw [Completion.coe_add, add_mul]

private theorem norm_leftMul_le (a : A) : ‖leftMul a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f =>
    (ContinuousLinearMap.opNorm_comp_le
      (ContinuousLinearMap.mul ℝ (Completion A) (a : Completion A))
      (show ℂ →L[ℝ] Completion A from f)).trans (by
        rw [← Completion.norm_coe a]
        exact mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_mul_apply_le ℝ (Completion A) (a : Completion A))
          (norm_nonneg _))

private theorem exists_norm_le_leftMul :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : A, ‖a‖ ≤ M * ‖leftMul a‖ := by
  let f : ℂ →L[ℝ] Completion A := Complex.reCLM.smulRight (1 : Completion A)
  refine ⟨‖f‖, norm_nonneg _, fun a => ?_⟩
  have h1 : ‖(show ℂ →L[ℝ] Completion A from leftMul a (show RealHom A from f))‖ ≤
      ‖leftMul a‖ * ‖f‖ :=
    (leftMul a).le_opNorm (show RealHom A from f)
  have h2 := (show ℂ →L[ℝ] Completion A from leftMul a (show RealHom A from f)).le_opNorm 1
  have h3 : (show ℂ →L[ℝ] Completion A from leftMul a (show RealHom A from f)) 1 =
      (a : Completion A) := by
    change (a : Completion A) * f 1 = (a : Completion A)
    simp [f]
  rw [h3, Completion.norm_coe, norm_one, mul_one] at h2
  linarith

private theorem pow_bound_real {q : ℝ} {L N : ℕ}
    (hs : ∀ z : ℂ, (∀ n : ℕ, 0 < n → n ≤ N → ‖(Chebyshev.T ℂ n).eval z - 1‖ ≤ q) →
      ‖(Chebyshev.T ℂ L).eval z - 1‖ ≤ 1 / 4)
    (a : A) (ha : ∀ n : ℕ, 0 < n → n ≤ N → ‖aeval a (Chebyshev.T ℤ n) - 1‖ ≤ q) :
    ∃ K : ℝ, ∀ k : ℕ, ‖(1 - aeval a (Chebyshev.T ℤ L)) ^ k‖ ≤ K * (1 / 2) ^ k := by
  have hmap : ∀ p : ℤ[X], leftMul (aeval a p) = aeval (leftMul a) p := fun p =>
    (Polynomial.aeval_algHom_apply (leftMul (A := A)).toIntAlgHom a p).symm
  obtain ⟨K, hK⟩ := pow_bound_complex hs (leftMul a) fun n hn hnN => by
    rw [← hmap, ← map_one (leftMul (A := A)), ← map_sub]
    exact (norm_leftMul_le _).trans (ha n hn hnN)
  obtain ⟨M, hM, hle⟩ := exists_norm_le_leftMul (A := A)
  refine ⟨M * K, fun k => (hle _).trans ?_⟩
  rw [map_pow, map_sub, map_one, hmap, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK k) hM

end RealAlgebra

/-! ### The square root argument -/

section SquareRoot

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- If `e` has powers decaying like `2⁻ᵏ` and `‖4e - 2e²‖ ≤ q < 2`, then
`‖e‖ ≤ 1 - √(1 - q/2)`. In other words `1 - e` is the principal square root of `1 - (2e - e²)`. -/
theorem norm_le_one_sub_sqrt_of_pow_bound {e : A} {q K : ℝ} (hq0 : 0 ≤ q) (hq : q < 2)
    (he : ‖(4 : ℝ) • e - (2 : ℝ) • (e * e)‖ ≤ q) (hK : ∀ k : ℕ, ‖e ^ k‖ ≤ K * (1 / 2) ^ k) :
    ‖e‖ ≤ 1 - √(1 - q / 2) := by
  set r : ℝ := 1 - √(1 - q / 2) with hr
  have hs0 : 0 < √(1 - q / 2) := Real.sqrt_pos.2 (by linarith)
  have hs1 : √(1 - q / 2) ^ 2 = 1 - q / 2 := Real.sq_sqrt (by linarith)
  have hs2 : √(1 - q / 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hrr : (q / 2 + r * r) / 2 = r := by nlinarith
  set x : A := (2 : ℝ) • e - e * e with hx
  have hxn : ‖x‖ ≤ q / 2 := by
    have h1 : (2 : ℝ) • x = (4 : ℝ) • e - (2 : ℝ) • (e * e) := by rw [hx]; module
    have h2 : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
    rw [h1] at h2
    linarith
  let u : ℕ → A := fun n => Nat.rec 0 (fun _ v => (1 / 2 : ℝ) • (x + v * v)) n
  have hu0 : u 0 = 0 := rfl
  have hus : ∀ n, u (n + 1) = (1 / 2 : ℝ) • (x + u n * u n) := fun n => rfl
  have hcx : Commute e x := ((Commute.refl e).smul_right _).sub_right
    ((Commute.refl e).mul_right (Commute.refl e))
  have hcu : ∀ n, Commute e (u n) := by
    intro n
    induction n with
    | zero => rw [hu0]; exact Commute.zero_right e
    | succ n ih => rw [hus]; exact (hcx.add_right (ih.mul_right ih)).smul_right _
  have hun : ∀ n, ‖u n‖ ≤ r := by
    intro n
    induction n with
    | zero => rw [hu0, norm_zero]; exact hr0
    | succ n ih =>
      rw [hus, norm_smul]
      have h1 : ‖x + u n * u n‖ ≤ q / 2 + r * r :=
        (norm_add_le _ _).trans (add_le_add hxn ((norm_mul_le _ _).trans
          (mul_le_mul ih ih (norm_nonneg _) hr0)))
      have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      rw [h2]
      linarith
  let P : ℕ → A := fun n => (2 ^ n : ℝ) • (e - u n)
  have hPs : ∀ n, P (n + 1) = P n * (e + u n) := by
    intro n
    have h1 : (e - u n) * (e + u n) = e * e - u n * u n := by
      rw [sub_mul, mul_add, mul_add, (hcu n).eq]; abel
    change (2 ^ (n + 1) : ℝ) • (e - u (n + 1)) = (2 ^ n : ℝ) • (e - u n) * (e + u n)
    rw [smul_mul_assoc, h1, hus, hx, pow_succ]
    module
  have hcP : ∀ n, Commute e (P n) := fun n =>
    ((Commute.refl e).sub_right (hcu n)).smul_right _
  have hPb : ∀ n k : ℕ, ‖e ^ k * P n‖ ≤ K * (1 / 2) ^ (k + 1) * (1 / 2 + r) ^ n := by
    intro n
    induction n with
    | zero =>
      intro k
      have h1 : P 0 = e := by simp [P, hu0]
      rw [h1, ← pow_succ, pow_zero, mul_one]
      exact hK (k + 1)
    | succ n ih =>
      intro k
      have h1 : e ^ k * P (n + 1) = e ^ (k + 1) * P n + e ^ k * P n * u n := by
        rw [hPs, mul_add, mul_add, pow_succ, ← (hcP n).eq, mul_assoc, mul_assoc]
      rw [h1]
      calc _ ≤ K * (1 / 2) ^ (k + 1 + 1) * (1 / 2 + r) ^ n +
            K * (1 / 2) ^ (k + 1) * (1 / 2 + r) ^ n * r :=
            (norm_add_le _ _).trans (add_le_add (ih (k + 1)) ((norm_mul_le _ _).trans
              (mul_le_mul (ih k) (hun n) (norm_nonneg _) ((norm_nonneg _).trans (ih k)))))
        _ = _ := by ring
  have hbound : ∀ n : ℕ, ‖e‖ ≤ r + K * (1 / 2) * ((1 / 2 + r) / 2) ^ n := by
    intro n
    have h1 := hPb n 0
    have h2 : ‖P n‖ = 2 ^ n * ‖e - u n‖ := by
      change ‖(2 ^ n : ℝ) • (e - u n)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [pow_zero, one_mul, h2, zero_add, pow_one] at h1
    have h3 : ‖e - u n‖ ≤ K * (1 / 2) * ((1 / 2 + r) / 2) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have h4 : ‖e‖ ≤ ‖u n‖ + ‖e - u n‖ := by
      simpa using norm_add_le (u n) (e - u n)
    linarith [hun n]
  have hlim : Tendsto (fun n : ℕ => r + K * (1 / 2) * ((1 / 2 + r) / 2) ^ n) atTop (𝓝 r) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 + r) / 2) (by linarith)
      (by linarith)).const_mul (K * (1 / 2))
    simpa using h.const_add r
  exact ge_of_tendsto' hlim hbound

end SquareRoot

/-! ### The gap theorem for Chebyshev polynomials of one element -/

/-- For `q < 2` there are integers `L, N` and a number `r < 1`, depending only on `q`, such that
in every real normed algebra (complete or not) the inequalities `‖T_n(a) - 1‖ ≤ q` for `1 ≤ n ≤ N`
imply `‖T_L(a) - 1‖ ≤ r`. -/
theorem exists_chebyshev_index {q : ℝ} (hq : q < 2) :
    ∃ L N : ℕ, 0 < L ∧ ∃ r : ℝ, r < 1 ∧
      ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℝ A] (a : A),
        (∀ n : ℕ, 0 < n → n ≤ N → ‖aeval a (Chebyshev.T ℤ n) - 1‖ ≤ q) →
          ‖aeval a (Chebyshev.T ℤ L) - 1‖ ≤ r := by
  obtain ⟨L, N, hL, hLN, hs⟩ := exists_scalar_index hq (by norm_num : (0 : ℝ) < 1 / 4)
  rcases lt_or_ge q 0 with hq0 | hq0
  · exact ⟨1, 1, one_pos, 0, one_pos, fun A _ _ a h =>
      absurd ((norm_nonneg _).trans (h 1 one_pos le_rfl)) (not_le.2 hq0)⟩
  refine ⟨L, N, hL, 1 - √(1 - q / 2), ?_, ?_⟩
  · linarith [Real.sqrt_pos.2 (by linarith : 0 < 1 - q / 2)]
  intro A _ _ a ha
  obtain ⟨K, hK⟩ := pow_bound_real hs a ha
  rw [norm_sub_rev]
  refine norm_le_one_sub_sqrt_of_pow_bound hq0 hq ?_ hK
  have h2 := ha (2 * L) (by omega) hLN
  have h3 : aeval a (Chebyshev.T ℤ ((2 * L : ℕ) : ℤ)) =
      2 * aeval a (Chebyshev.T ℤ L) ^ 2 - 1 := by
    push_cast
    have h2' : aeval a (2 : ℤ[X]) = (2 : A) := map_ofNat _ 2
    rw [Chebyshev.T_mul, Chebyshev.T_two]
    simp [h2']
  rw [h3] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [← norm_neg]
  congr 1
  set b := aeval a (Chebyshev.T ℤ L)
  have h4 : (2 : A) * b ^ 2 = (2 : ℝ) • (b * b) := by
    rw [sq, two_mul, two_smul]
  rw [h4]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  module

private theorem eq_zero_of_doubling {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {r : ℝ}
    (hr : r < 1) (e : ℕ → A) (hb : ∀ k, ‖e k‖ ≤ r)
    (hd : ∀ k, e (k + 1) = (4 : ℝ) • e k - (2 : ℝ) • (e k * e k)) : e 0 = 0 := by
  have hstep : ∀ k, 2 * ‖e k‖ ≤ ‖e (k + 1)‖ := by
    intro k
    have h1 : (4 : ℝ) • e k = e (k + 1) + (2 : ℝ) • (e k * e k) := by rw [hd]; abel
    have h2 : ‖(4 : ℝ) • e k‖ = 4 * ‖e k‖ := by rw [norm_smul]; norm_num
    have h3 : ‖(2 : ℝ) • (e k * e k)‖ ≤ 2 * (‖e k‖ * ‖e k‖) := by
      rw [norm_smul]
      have : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
    have h4 := norm_add_le (e (k + 1)) ((2 : ℝ) • (e k * e k))
    rw [← h1, h2] at h4
    nlinarith [norm_nonneg (e k), hb k]
  have hpow : ∀ k, 2 ^ k * ‖e 0‖ ≤ ‖e k‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; linarith [hstep k]
  by_contra hne
  have hpos : 0 < ‖e 0‖ := norm_pos_iff.2 hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖e 0‖) (one_lt_two)
  rw [div_lt_iff₀ hpos] at hk
  linarith [hpow k, hb k]

/-- Zero-two law for cosine sequences: for `q < 2` there is `L ≥ 1`, depending only on `q`, such
that in every real normed algebra `‖T_n(a) - 1‖ ≤ q` for all `n ≥ 1` implies `T_L(a) = 1`. The
conclusion `a = 1` fails in general, for instance for `a = -1/2`, where `q = 3/2`. -/
theorem exists_chebyshev_eq_one {q : ℝ} (hq : q < 2) :
    ∃ L : ℕ, 0 < L ∧ ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℝ A] (a : A),
      (∀ n : ℕ, 0 < n → ‖aeval a (Chebyshev.T ℤ n) - 1‖ ≤ q) →
        aeval a (Chebyshev.T ℤ L) = 1 := by
  obtain ⟨L, N, hL, r, hr, h⟩ := exists_chebyshev_index.{u} hq
  refine ⟨L, hL, fun A _ _ a ha => ?_⟩
  have key := eq_zero_of_doubling hr
    (fun k : ℕ => 1 - aeval a (Chebyshev.T ℤ ((2 ^ k * L : ℕ) : ℤ))) (fun k => ?_) (fun k => ?_)
  · simpa using (sub_eq_zero.1 key).symm
  · have h1 := h A (aeval a (Chebyshev.T ℤ ((2 ^ k : ℕ) : ℤ))) fun n hn _ => by
      rw [← Polynomial.aeval_comp, ← Chebyshev.T_mul]
      exact_mod_cast ha (n * 2 ^ k) (by positivity)
    rw [← Polynomial.aeval_comp, ← Chebyshev.T_mul, norm_sub_rev] at h1
    have h2 : ((2 ^ k * L : ℕ) : ℤ) = (L : ℤ) * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
    simpa only [h2] using h1
  · have h2 : ((2 ^ (k + 1) * L : ℕ) : ℤ) = 2 * ((2 ^ k * L : ℕ) : ℤ) := by push_cast; ring
    have h3 : aeval a (Chebyshev.T ℤ ((2 ^ (k + 1) * L : ℕ) : ℤ)) =
        2 * aeval a (Chebyshev.T ℤ ((2 ^ k * L : ℕ) : ℤ)) ^ 2 - 1 := by
      have h2' : aeval a (2 : ℤ[X]) = (2 : A) := map_ofNat _ 2
      rw [h2, Chebyshev.T_mul, Chebyshev.T_two]
      simp [h2']
    simp only [h3]
    set b := aeval a (Chebyshev.T ℤ ((2 ^ k * L : ℕ) : ℤ))
    have h4 : (2 : A) * b ^ 2 = (2 : ℝ) • (b * b) := by
      rw [sq, two_mul, two_smul]
    rw [h4]
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    module

/-! ### Cosine functions on the real line -/

section CosineFunctions

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (C : CosineFunction A)

omit [NormedAlgebra ℝ A] in
/-- Push a cosine function with values in a normed ring `A` forward into its uniform completion
`UniformSpace.Completion A`. -/
noncomputable def completionCosine : CosineFunction (Completion A) where
  toFun t := ((C t : A) : Completion A)
  zero' := by simp [Completion.coe_one]
  dalembert' t s := by
    rw [← Completion.coe_add, C.dalembert, Completion.coe_mul, Completion.coe_mul]
    congr 2
    rw [← one_add_one_eq_two, ← one_add_one_eq_two, Completion.coe_add, Completion.coe_one]

omit [NormedAlgebra ℝ A] in
/-- Pushing a cosine function into `UniformSpace.Completion A` preserves `‖C t - 1‖` identically. -/
theorem norm_completionCosine_sub_one (t : ℝ) :
    ‖completionCosine C t - 1‖ = ‖C t - 1‖ := by
  change ‖((C t : A) : Completion A) - 1‖ = ‖C t - 1‖
  rw [← Completion.coe_one, ← Completion.coe_sub, Completion.norm_coe]

/-- **Local zero-two law, eventual form.** If for some `q < 2` the bound `‖C t - 1‖ ≤ q` holds for
all sufficiently small `t > 0`, then `C t → 1` in norm as `t → 0`. No continuity is assumed. -/
theorem tendsto_one_of_eventually_le {q : ℝ} (hq : q < 2)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖C t - 1‖ ≤ q) : Tendsto C (𝓝 0) (𝓝 1) := by
  obtain ⟨t₀, ht₀, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  have ht₀' : 0 < t₀ := ht₀
  obtain ⟨L, N, hL, r, hr, hgap⟩ := exists_chebyshev_index hq
  refine C.tendsto_one_of_eventually_le (q := r) (by linarith) ?_
  have hpos : 0 < t₀ / (N + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT hpos] with t ht
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 := hgap A (C (t / L)) fun n hn hnN => by
    rw [← C.apply_nat_mul]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hnN' : (n : ℝ) ≤ N + 1 := by exact_mod_cast hnN.trans (Nat.le_succ N)
    refine hb ⟨mul_pos hn0 (div_pos ht.1 hL0), ?_⟩
    calc (n : ℝ) * (t / L) ≤ (N + 1) * t :=
          mul_le_mul hnN' (div_le_self ht.1.le hL1) (div_pos ht.1 hL0).le (by positivity)
      _ ≤ t₀ := by
          have h2 := (le_div_iff₀ (by positivity)).1 ht.2
          linarith
  rwa [← C.apply_nat_mul, mul_div_cancel₀ t hL0.ne'] at h1

/-- **Local zero-two law.** If `‖C t - 1‖ ≤ q < 2` for `0 < t ≤ t₀`, where `t₀ > 0`, then
`‖C t - 1‖ → 0` as `t → 0+`. -/
theorem zero_two {q t₀ : ℝ} (hq : q < 2) (ht₀ : 0 < t₀)
    (h : ∀ t ∈ Set.Ioc 0 t₀, ‖C t - 1‖ ≤ q) :
    Tendsto (fun t => ‖C t - 1‖) (𝓝[>] 0) (𝓝 0) :=
  C.tendsto_nhds_zero_iff.1 <| tendsto_one_of_eventually_le C hq <| by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht using h t ht

omit [NormedAlgebra ℝ A] in
private theorem exists_real_of_lt_two {y : ENNReal} (hy : y < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 2 ∧ ∀ x : A, ‖x‖ₑ ≤ y → ‖x‖ ≤ q := by
  have hy' : y ≠ ⊤ := (hy.trans (by finiteness)).ne
  refine ⟨y.toReal, ENNReal.toReal_nonneg, ?_, fun x hx => ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal hy' (by finiteness)).2 hy
  · simpa using ENNReal.toReal_mono hy' hx

/-- **Local zero-two law, upper limit form.** In any real normed algebra (with no completeness or
continuity assumption) `limsup_{t → 0+} ‖C t - 1‖ < 2` if and only if `C t → 1` in norm as
`t → 0`. The upper limit is taken in `[0, ∞]`, so that local boundedness is not presupposed. -/
theorem limsup_lt_two_iff :
    limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) < 2 ↔ Tendsto C (𝓝 0) (𝓝 1) := by
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := exists_between h
    obtain ⟨q, -, hq, hx⟩ := exists_real_of_lt_two (A := A) hy'
    refine tendsto_one_of_eventually_le C hq ?_
    filter_upwards [eventually_lt_of_limsup_lt hy] with t ht using hx _ ht.le
  · intro h
    exact ((CosineFunction.limsup_lt_three_halves_iff C).2 h).trans
      (ENNReal.div_lt_of_lt_mul (by norm_num))

/-- If `A` is complete and `limsup_{t → 0+} ‖C t - 1‖ < 2`, then `C t = ∑ t^{2n} aⁿ / (2n)!` for a
unique element `a` of `A`. -/
theorem existsUnique_hasSum_of_limsup_lt_two [CompleteSpace A]
    (h : limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) < 2) :
    ∃! a : A, ∀ t : ℝ, HasSum (fun n : ℕ => (t ^ (2 * n) / (2 * n)! : ℝ) • a ^ n) (C t) :=
  existsUnique_hasSum_of_tendsto_one C ((limsup_lt_two_iff C).1 h)

/-- **Global zero-two law.** If `‖C t - 1‖ ≤ q < 2` for all `t > 0`, then `C t = 1` for all real
`t`. No continuity is assumed. -/
theorem global_zero_two {q : ℝ} (hq : q < 2) (h : ∀ t : ℝ, 0 < t → ‖C t - 1‖ ≤ q) (t : ℝ) :
    C t = 1 := by
  obtain ⟨L, hL, hone⟩ := exists_chebyshev_eq_one hq
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : ∀ s : ℝ, 0 < s → C s = 1 := fun s hs => by
    have h1 := hone A (C (s / L)) fun n hn => by
      rw [← C.apply_nat_mul]
      exact h _ (mul_pos (by exact_mod_cast hn) (div_pos hs hL0))
    rwa [← C.apply_nat_mul, mul_div_cancel₀ s hL0.ne'] at h1
  rw [← C.map_abs]
  rcases (abs_nonneg t).eq_or_lt with h0 | h0
  · rw [← h0, C.map_zero]
  · exact hpos _ h0

/-- **Global zero-two law, supremum form.** `sup_t ‖C t - 1‖ < 2` if and only if `C` is the
constant function `1`. -/
theorem iSup_lt_two_iff : (⨆ t : ℝ, ‖C t - 1‖ₑ) < 2 ↔ ∀ t : ℝ, C t = 1 := by
  constructor
  · intro h
    obtain ⟨q, -, hq, hx⟩ := exists_real_of_lt_two (A := A) h
    exact global_zero_two C hq fun t _ => hx _ (le_iSup (fun t : ℝ => ‖C t - 1‖ₑ) t)
  · intro h
    simp [h]

end CosineFunctions

/-- **Zero-two law for operators.** If an operator cosine function on a real or complex Banach space
satisfies `limsup_{t → 0+} ‖C t - 1‖ < 2`, then its generator is everywhere defined and equal to a
bounded operator `a`, and `C t = ∑ t^{2n} aⁿ / (2n)!` in operator norm. Strong continuity is not
assumed. -/
theorem exists_bounded_generator_of_limsup_lt_two {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (C : CosineFunction (X →L[𝕜] X))
    (h : limsup (fun t => ‖C t - 1‖ₑ) (𝓝[>] (0 : ℝ)) < 2) :
    ∃ a : X →L[𝕜] X, (∀ x y : X, HasGeneratorAt C x y ↔ y = a x) ∧
      ∀ t : ℝ, HasSum (fun n : ℕ => ((t ^ (2 * n) / (2 * n)! : ℝ) : 𝕜) • a ^ n) (C t) := by
  let _ : NormedAlgebra ℝ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℝ 𝕜 (X →L[𝕜] X)
  exact exists_bounded_generator C ((limsup_lt_two_iff C).1 h)

end CosineNormGapAndPisier.CosineZeroTwo
