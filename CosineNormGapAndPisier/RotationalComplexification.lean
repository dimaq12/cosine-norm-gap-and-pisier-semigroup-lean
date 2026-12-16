/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.KConvexToBConvex

set_option maxSynthPendingDepth 3

/-!
# The rotational complexification of a real normed space

Let `X` be a normed space over the reals. Its *rotational complexification* `RotComplex X` is the
product `X × X`, written `x + i y`, with the complex scalar action

`(u + i v) • (x, y) = (u • x - v • y, u • y + v • x)`

and the norm

`‖(x, y)‖ = √(π⁻¹ * ∫ θ in 0..2π, ‖cos θ • x - sin θ • y‖ ^ 2)`,

that is, the square root of the mean over a full turn of the squared norm of the rotated vector
`cos θ • x - sin θ • y`, normalised by `π⁻¹` rather than `(2 π)⁻¹` so that the embedding
`x ↦ (x, 0)` is isometric (equivalently: the mean of twice the squared norm).

Main results:
* `RotComplex.rotNorm_smul`: the norm is *exactly* homogeneous for complex scalars; this is the
  invariance of the integral over a full turn under a shift of the angle;
* `RotComplex.incl`: the map `x ↦ (x, 0)` is a real linear isometry of `X` into `RotComplex X`;
* `RotComplex.max_norm_le` and `RotComplex.norm_le_sqrt`: the sharp two-sided comparison
  `max (‖x‖, ‖y‖) ≤ ‖(x, y)‖ ≤ √(1 + 2 / π) * √(‖x‖ ^ 2 + ‖y‖ ^ 2)`,
  whence completeness of `RotComplex X` for complete `X`;
* `HasSignAverageWith`, a name for the averaged sign inequality proved in `BConvexAverage`, with
  the transfers `hasSignAverageWith_of_isBConvexWith`, `HasSignAverageWith.rotComplex`,
  `HasSignAverageWith.piLp` and `HasSignAverageWith.isBConvexWith`, whose composite
  `isBConvexWith_rotComplex : IsBConvexWith X k η → IsBConvexWith (RotComplex X) k
  (averageDefect k η / 2)` transfers B-convexity to the complexification with no further loss of
  parameters. Transferring the *property* `IsBConvexWith` and recovering the averaged inequality
  afterwards would apply `averageDefect` a second time and replace `β = averageDefect k η` by
  `averageDefect k (β / 2)`, smaller by a factor of order `16 k ^ 2 / β`;
* `RotComplex.norm_rademacherProjection_le`: the norm of the first-order projection on `X`-valued
  cube functions over the reals is at most its norm on `RotComplex X`-valued cube functions over
  the complex field, because `incl` is a real linear isometry commuting with the projection;
* `norm_rademacherProjection_eq_real`: for every scalar field `𝕜` with `[RCLike 𝕜]` the norm of
  the first-order projection equals its norm over the reals, since the projection has real
  coefficients. No case split on the scalar field is needed anywhere.

A remark on the alternative *Taylor* (supremum) norm `sup θ, ‖cos θ • x - sin θ • y‖`: it is also
exactly homogeneous and also extends `‖·‖` isometrically, and it is equivalent to the norm used
here with the universal constants `‖·‖_T ≤ ‖·‖ ≤ √2 * ‖·‖_T`. It therefore *does* preserve
B-convexity as a qualitative property; what it fails to preserve is B-convexity with *given*
parameters `(k, η)`, which is what the quantitative chain needs. The quadratic norm is used here
for that reason alone.
-/

open Finset

namespace CosineNormGapAndPisier.RotationalComplexification

open BConvexAverage WalshPoissonSemigroup KConvexToBConvex

/-- The rotational complexification of `X`: the product `X × X`, carrying the complex scalar
action `(u + i v) • (x, y) = (u • x - v • y, u • y + v • x)` and the quadratic rotational norm. -/
def RotComplex (X : Type*) : Type _ := X × X

namespace RotComplex

/-! ### The complex vector space structure -/

section Basic

variable {X : Type*}

/-- The element `x + i y` of the rotational complexification. -/
def mk (x y : X) : RotComplex X := (x, y)

/-- The real part of an element of the rotational complexification. -/
def re (p : RotComplex X) : X := Prod.fst p

/-- The imaginary part of an element of the rotational complexification. -/
def im (p : RotComplex X) : X := Prod.snd p

theorem ext {p q : RotComplex X} (hre : p.re = q.re) (him : p.im = q.im) : p = q :=
  Prod.ext hre him

@[simp] theorem re_mk (x y : X) : (mk x y).re = x := rfl

@[simp] theorem im_mk (x y : X) : (mk x y).im = y := rfl

end Basic

section Group

variable {X : Type*} [AddCommGroup X]

instance instAddCommGroup : AddCommGroup (RotComplex X) :=
  inferInstanceAs (AddCommGroup (X × X))

@[simp] theorem re_zero : (0 : RotComplex X).re = 0 := rfl

@[simp] theorem im_zero : (0 : RotComplex X).im = 0 := rfl

@[simp] theorem re_add (p q : RotComplex X) : (p + q).re = p.re + q.re := rfl

@[simp] theorem im_add (p q : RotComplex X) : (p + q).im = p.im + q.im := rfl

@[simp] theorem re_neg (p : RotComplex X) : (-p).re = -p.re := rfl

@[simp] theorem im_neg (p : RotComplex X) : (-p).im = -p.im := rfl

end Group

section Algebraic

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

instance instSMulComplex : SMul ℂ (RotComplex X) :=
  ⟨fun c p => mk (c.re • p.re - c.im • p.im) (c.re • p.im + c.im • p.re)⟩

@[simp] theorem re_smul (c : ℂ) (p : RotComplex X) :
    (c • p).re = c.re • p.re - c.im • p.im := rfl

@[simp] theorem im_smul (c : ℂ) (p : RotComplex X) :
    (c • p).im = c.re • p.im + c.im • p.re := rfl

instance instModuleComplex : Module ℂ (RotComplex X) where
  one_smul p := by
    apply ext <;> simp
  mul_smul c d p := by
    apply ext <;>
      simp only [re_smul, im_smul, Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub,
        smul_add, smul_smul] <;>
      abel
  smul_zero c := by
    apply ext <;> simp
  smul_add c p q := by
    apply ext <;> simp only [re_smul, im_smul, re_add, im_add, smul_add] <;> abel
  add_smul c d p := by
    apply ext <;>
      simp only [re_smul, im_smul, re_add, im_add, Complex.add_re, Complex.add_im, add_smul] <;>
      abel
  zero_smul p := by
    apply ext <;> simp

@[simp] theorem re_real_smul (r : ℝ) (p : RotComplex X) : (r • p).re = r • p.re := by
  rw [← Complex.coe_smul r p, re_smul]
  simp

@[simp] theorem im_real_smul (r : ℝ) (p : RotComplex X) : (r • p).im = r • p.im := by
  rw [← Complex.coe_smul r p, im_smul]
  simp

/-! ### The rotated vector -/

/-- The rotated vector `cos θ • x - sin θ • y` attached to `p = x + i y` and the angle `θ`. -/
noncomputable def rotVec (p : RotComplex X) (θ : ℝ) : X :=
  Real.cos θ • p.re - Real.sin θ • p.im

@[simp] theorem rotVec_zero (θ : ℝ) : rotVec (0 : RotComplex X) θ = 0 := by simp [rotVec]

theorem rotVec_add (p q : RotComplex X) (θ : ℝ) :
    rotVec (p + q) θ = rotVec p θ + rotVec q θ := by
  simp only [rotVec, re_add, im_add, smul_add]
  abel

theorem rotVec_neg (p : RotComplex X) (θ : ℝ) : rotVec (-p) θ = -rotVec p θ := by
  simp only [rotVec, re_neg, im_neg, smul_neg]
  abel

/-- The rotated vector at a fixed angle, as an additive homomorphism. -/
noncomputable def rotVecHom (θ : ℝ) : RotComplex X →+ X where
  toFun p := rotVec p θ
  map_zero' := rotVec_zero θ
  map_add' p q := rotVec_add p q θ

@[simp] theorem rotVecHom_apply (θ : ℝ) (p : RotComplex X) : rotVecHom θ p = rotVec p θ := rfl

theorem rotVec_sum {ι : Type*} (s : Finset ι) (z : ι → RotComplex X) (θ : ℝ) :
    rotVec (∑ i ∈ s, z i) θ = ∑ i ∈ s, rotVec (z i) θ := by
  exact map_sum (rotVecHom (X := X) θ) z s

theorem rotVec_zsmul (n : ℤ) (p : RotComplex X) (θ : ℝ) :
    rotVec (n • p) θ = n • rotVec p θ := by
  exact (rotVecHom (X := X) θ).map_zsmul n p

theorem rotVec_units_smul (u : ℤˣ) (p : RotComplex X) (θ : ℝ) :
    rotVec (u • p) θ = u • rotVec p θ := by
  rw [Units.smul_def, Units.smul_def, rotVec_zsmul]

theorem rotVec_signSum {k : ℕ} (θ : Fin k → ℤˣ) (z : Fin k → RotComplex X) (t : ℝ) :
    rotVec (∑ i, θ i • z i) t = ∑ i, θ i • rotVec (z i) t := by
  rw [rotVec_sum]
  exact Finset.sum_congr rfl fun i _ => rotVec_units_smul (θ i) (z i) t

/-- The rotated vector is `2 π`-periodic in the angle. -/
theorem rotVec_periodic (p : RotComplex X) : Function.Periodic (rotVec p) (2 * Real.pi) := by
  intro θ
  simp [rotVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Shift of the angle.** Multiplying by the complex scalar `c` scales the rotated vector by
`‖c‖` and shifts the angle by `arg c`. -/
theorem rotVec_smul (c : ℂ) (p : RotComplex X) (θ : ℝ) :
    rotVec (c • p) θ = ‖c‖ • rotVec p (θ + c.arg) := by
  have hre : ‖c‖ * Real.cos c.arg = c.re := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h0 : ‖c‖ ≠ 0 := by simpa using hc
      rw [Complex.cos_arg hc]
      field_simp
  have him : ‖c‖ * Real.sin c.arg = c.im := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have h0 : ‖c‖ ≠ 0 := by simpa using hc
      rw [Complex.sin_arg]
      field_simp
  simp only [rotVec, re_smul, im_smul, Real.cos_add, Real.sin_add, smul_sub, smul_add, smul_smul,
    ← hre, ← him]
  module

end Algebraic

/-! ### The norm -/

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem continuous_rotVec (p : RotComplex X) : Continuous (rotVec p) :=
  (Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const)

theorem continuous_rotVec_sq (p : RotComplex X) : Continuous fun θ => ‖rotVec p θ‖ ^ 2 :=
  ((continuous_rotVec p).norm).pow 2

/-- The integral over a full turn of the squared norm of the rotated vector. -/
noncomputable def rotIntegral (p : RotComplex X) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ ^ 2

/-- The rotational norm: the square root of `π⁻¹` times the integral over a full turn of the
squared norm of the rotated vector. -/
noncomputable def rotNorm (p : RotComplex X) : ℝ := √(Real.pi⁻¹ * rotIntegral p)

theorem rotIntegral_nonneg (p : RotComplex X) : 0 ≤ rotIntegral p :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

theorem periodic_rotVec_sq (p : RotComplex X) :
    Function.Periodic (fun θ => ‖rotVec p θ‖ ^ 2) (2 * Real.pi) := fun θ => by
  simp only [rotVec_periodic p θ]

/-- Shifting the angle does not change the integral over a full turn. -/
theorem rotIntegral_shift (p : RotComplex X) (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p (θ + φ)‖ ^ 2) = rotIntegral p := by
  rw [intervalIntegral.integral_comp_add_right (f := fun θ => ‖rotVec p θ‖ ^ 2) φ, zero_add,
    show 2 * Real.pi + φ = φ + 2 * Real.pi by ring]
  simpa [rotIntegral] using (periodic_rotVec_sq p).intervalIntegral_add_eq φ 0

theorem rotIntegral_smul (c : ℂ) (p : RotComplex X) :
    rotIntegral (c • p) = ‖c‖ ^ 2 * rotIntegral p := by
  have h : ∀ θ : ℝ, ‖rotVec (c • p) θ‖ ^ 2 = ‖c‖ ^ 2 * ‖rotVec p (θ + c.arg)‖ ^ 2 := fun θ => by
    rw [rotVec_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg c), mul_pow]
  rw [rotIntegral]
  simp only [h]
  rw [intervalIntegral.integral_const_mul, rotIntegral_shift]

/-- **Exact homogeneity over the complex scalars.** -/
theorem rotNorm_smul (c : ℂ) (p : RotComplex X) : rotNorm (c • p) = ‖c‖ * rotNorm p := by
  rw [rotNorm, rotNorm, rotIntegral_smul,
    show Real.pi⁻¹ * (‖c‖ ^ 2 * rotIntegral p) = ‖c‖ ^ 2 * (Real.pi⁻¹ * rotIntegral p) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

theorem rotNorm_zero : rotNorm (0 : RotComplex X) = 0 := by
  simp [rotNorm, rotIntegral]

theorem rotNorm_neg (p : RotComplex X) : rotNorm (-p) = rotNorm p := by
  have h : ∀ θ : ℝ, ‖rotVec (-p) θ‖ ^ 2 = ‖rotVec p θ‖ ^ 2 := fun θ => by
    rw [rotVec_neg, norm_neg]
  simp only [rotNorm, rotIntegral, h]

/-! ### Cauchy–Schwarz and the triangle inequality -/

private lemma le_sqrt_mul_sqrt_of_quadratic {a b d : ℝ} (ha : 0 ≤ a)
    (key : ∀ t : ℝ, 0 ≤ a - 2 * t * d + t ^ 2 * b) : d ≤ √a * √b := by
  have hdisc : discrim b (-(2 * d)) a ≤ 0 :=
    discrim_le_zero (a := b) (b := -(2 * d)) (c := a) fun t => by nlinarith [key t]
  rw [discrim] at hdisc
  have hd2 : d ^ 2 ≤ a * b := by nlinarith
  calc d ≤ |d| := le_abs_self d
    _ = √(d ^ 2) := (Real.sqrt_sq_eq_abs d).symm
    _ ≤ √(a * b) := Real.sqrt_le_sqrt hd2
    _ = √a * √b := Real.sqrt_mul ha b

/-- Cauchy–Schwarz for the integral over a full turn of continuous functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ)
      ≤ √(∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ 2)
        * √(∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ 2) := by
  refine le_sqrt_mul_sqrt_of_quadratic
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _) fun t => ?_
  have h1 : (0 : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ - t * v θ) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  have i1 : IntervalIntegrable (fun θ => u θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hu.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => 2 * t * (u θ * v θ)) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (hu.mul hv)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => t ^ 2 * v θ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hv.pow 2)).intervalIntegrable _ _
  have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ - t * v θ) ^ 2)
      = (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ 2)
        - 2 * t * (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * v θ)
        + t ^ 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), v θ ^ 2) := by
    rw [intervalIntegral.integral_congr
      (g := fun θ => u θ ^ 2 - 2 * t * (u θ * v θ) + t ^ 2 * v θ ^ 2) fun θ _ => by ring,
      intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

theorem rotNorm_add_le (p q : RotComplex X) : rotNorm (p + q) ≤ rotNorm p + rotNorm q := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hπ : (0 : ℝ) ≤ Real.pi⁻¹ := by positivity
  have hA := rotIntegral_nonneg p
  have hB := rotIntegral_nonneg q
  have i1 : IntervalIntegrable (fun θ => ‖rotVec p θ‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_rotVec_sq p).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => 2 * (‖rotVec p θ‖ * ‖rotVec q θ‖))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_rotVec p).norm.mul
      (continuous_rotVec q).norm)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => ‖rotVec q θ‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_rotVec_sq q).intervalIntegrable _ _
  have hD : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ * ‖rotVec q θ‖)
      ≤ √(rotIntegral p) * √(rotIntegral q) := by
    simpa [rotIntegral] using
      integral_mul_le_sqrt_mul_sqrt ((continuous_rotVec p).norm) ((continuous_rotVec q).norm)
  have hC : rotIntegral (p + q)
      ≤ rotIntegral p + 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ * ‖rotVec q θ‖)
        + rotIntegral q := by
    have hstep : rotIntegral (p + q)
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (‖rotVec p θ‖ ^ 2 + 2 * (‖rotVec p θ‖ * ‖rotVec q θ‖) + ‖rotVec q θ‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on hpi
        ((continuous_rotVec_sq (p + q)).intervalIntegrable _ _) ((i1.add i2).add i3) fun θ _ => ?_
      have h := norm_add_le (rotVec p θ) (rotVec q θ)
      rw [rotVec_add]
      nlinarith [norm_nonneg (rotVec p θ), norm_nonneg (rotVec q θ),
        norm_nonneg (rotVec p θ + rotVec q θ)]
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul] at hstep
    exact hstep
  have hAB : rotIntegral (p + q) ≤ (√(rotIntegral p) + √(rotIntegral q)) ^ 2 := by
    have e : (√(rotIntegral p) + √(rotIntegral q)) ^ 2
        = rotIntegral p + 2 * (√(rotIntegral p) * √(rotIntegral q)) + rotIntegral q := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    rw [e]
    linarith
  calc rotNorm (p + q) = √(Real.pi⁻¹ * rotIntegral (p + q)) := rfl
    _ ≤ √(Real.pi⁻¹ * (√(rotIntegral p) + √(rotIntegral q)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = √Real.pi⁻¹ * (√(rotIntegral p) + √(rotIntegral q)) := by
        rw [Real.sqrt_mul hπ, Real.sqrt_sq (by positivity)]
    _ = rotNorm p + rotNorm q := by
        rw [rotNorm, rotNorm, Real.sqrt_mul hπ, Real.sqrt_mul hπ]; ring

/-! ### The lower comparison -/

private lemma integral_cos_sq_turn :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.cos_two_pi, Real.sin_two_pi]

private lemma integral_sin_sq_turn :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp [Real.cos_two_pi, Real.sin_two_pi]

private lemma rotIntegral_reflect (p : RotComplex X) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p (-θ)‖ ^ 2) = rotIntegral p := by
  rw [intervalIntegral.integral_comp_neg (f := fun θ => ‖rotVec p θ‖ ^ 2)]
  simpa [rotIntegral] using (periodic_rotVec_sq p).intervalIntegral_add_eq (-(2 * Real.pi)) 0

private lemma rotVec_add_reflect (p : RotComplex X) (θ : ℝ) :
    rotVec p θ + rotVec p (-θ) = (2 * Real.cos θ) • p.re := by
  simp only [rotVec, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add, two_mul, add_smul]
  abel

private lemma rotVec_sub_reflect (p : RotComplex X) (θ : ℝ) :
    rotVec p (-θ) - rotVec p θ = (2 * Real.sin θ) • p.im := by
  simp only [rotVec, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add, two_mul, add_smul]
  abel

/-- The real part is controlled by the rotational norm. -/
theorem pi_mul_norm_re_sq_le (p : RotComplex X) : Real.pi * ‖p.re‖ ^ 2 ≤ rotIntegral p := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have i1 : IntervalIntegrable (fun θ => ‖rotVec p θ‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_rotVec_sq p).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => ‖rotVec p (-θ)‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) :=
    (((continuous_rotVec p).comp continuous_neg).norm.pow 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => 2 * ‖p.re‖ ^ 2 * Real.cos θ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * ‖p.re‖ ^ 2 * Real.cos θ ^ 2)
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖rotVec p θ‖ ^ 2 + ‖rotVec p (-θ)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hpi i3 (i1.add i2) fun θ _ => ?_
    have h := norm_add_le (rotVec p θ) (rotVec p (-θ))
    rw [rotVec_add_reflect, norm_smul, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num] at h
    nlinarith [norm_nonneg (rotVec p θ), norm_nonneg (rotVec p (-θ)), norm_nonneg p.re,
      abs_nonneg (Real.cos θ), sq_abs (Real.cos θ),
      mul_nonneg (abs_nonneg (Real.cos θ)) (norm_nonneg p.re),
      sq_nonneg (‖rotVec p θ‖ - ‖rotVec p (-θ)‖)]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq_turn,
    intervalIntegral.integral_add i1 i2, rotIntegral_reflect] at hstep
  have hself : rotIntegral p = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ ^ 2 := rfl
  rw [← hself] at hstep
  linarith

/-- The imaginary part is controlled by the rotational norm. -/
theorem pi_mul_norm_im_sq_le (p : RotComplex X) : Real.pi * ‖p.im‖ ^ 2 ≤ rotIntegral p := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have i1 : IntervalIntegrable (fun θ => ‖rotVec p θ‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_rotVec_sq p).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => ‖rotVec p (-θ)‖ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) :=
    (((continuous_rotVec p).comp continuous_neg).norm.pow 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => 2 * ‖p.im‖ ^ 2 * Real.sin θ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * ‖p.im‖ ^ 2 * Real.sin θ ^ 2)
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖rotVec p θ‖ ^ 2 + ‖rotVec p (-θ)‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hpi i3 (i1.add i2) fun θ _ => ?_
    have h := norm_sub_le (rotVec p (-θ)) (rotVec p θ)
    rw [rotVec_sub_reflect, norm_smul, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num] at h
    nlinarith [norm_nonneg (rotVec p θ), norm_nonneg (rotVec p (-θ)), norm_nonneg p.im,
      abs_nonneg (Real.sin θ), sq_abs (Real.sin θ),
      mul_nonneg (abs_nonneg (Real.sin θ)) (norm_nonneg p.im),
      sq_nonneg (‖rotVec p θ‖ - ‖rotVec p (-θ)‖)]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_turn,
    intervalIntegral.integral_add i1 i2, rotIntegral_reflect] at hstep
  have hself : rotIntegral p = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ ^ 2 := rfl
  rw [← hself] at hstep
  linarith

theorem norm_re_le_rotNorm (p : RotComplex X) : ‖p.re‖ ≤ rotNorm p := by
  have h := pi_mul_norm_re_sq_le p
  have h2 : ‖p.re‖ ^ 2 ≤ Real.pi⁻¹ * rotIntegral p := by
    rw [inv_mul_eq_div, le_div_iff₀ Real.pi_pos]
    linarith
  calc ‖p.re‖ = √(‖p.re‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(Real.pi⁻¹ * rotIntegral p) := Real.sqrt_le_sqrt h2
    _ = rotNorm p := rfl

theorem norm_im_le_rotNorm (p : RotComplex X) : ‖p.im‖ ≤ rotNorm p := by
  have h := pi_mul_norm_im_sq_le p
  have h2 : ‖p.im‖ ^ 2 ≤ Real.pi⁻¹ * rotIntegral p := by
    rw [inv_mul_eq_div, le_div_iff₀ Real.pi_pos]
    linarith
  calc ‖p.im‖ = √(‖p.im‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(Real.pi⁻¹ * rotIntegral p) := Real.sqrt_le_sqrt h2
    _ = rotNorm p := rfl

theorem rotNorm_eq_zero (p : RotComplex X) (h : rotNorm p = 0) : p = 0 := by
  refine ext ?_ ?_ <;> simp only [re_zero, im_zero]
  · have hr := norm_re_le_rotNorm p
    rw [h] at hr
    exact norm_le_zero_iff.1 hr
  · have hi := norm_im_le_rotNorm p
    rw [h] at hi
    exact norm_le_zero_iff.1 hi

/-! ### The normed space structure -/

/-- The rotational complexification as a normed group. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RotComplex X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := rotNorm
      map_zero' := rotNorm_zero
      add_le' := rotNorm_add_le
      neg' := rotNorm_neg
      eq_zero_of_map_eq_zero' := rotNorm_eq_zero }

theorem norm_def (p : RotComplex X) : ‖p‖ = rotNorm p := rfl

/-- The rotational complexification as a complex normed space. The homogeneity is exact. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (RotComplex X) where
  norm_smul_le c p := (rotNorm_smul c p).le

theorem norm_smul_eq (c : ℂ) (p : RotComplex X) : ‖c • p‖ = ‖c‖ * ‖p‖ := rotNorm_smul c p

theorem norm_sq_eq_integral (p : RotComplex X) :
    ‖p‖ ^ 2 = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ ^ 2 := by
  rw [norm_def, rotNorm, Real.sq_sqrt (mul_nonneg (by positivity) (rotIntegral_nonneg p))]
  rfl

/-! ### The isometric real embedding -/

/-- The embedding `x ↦ x + i 0` of `X` into its rotational complexification, a real linear
isometry. -/
noncomputable def incl : X →ₗᵢ[ℝ] RotComplex X where
  toFun x := mk x 0
  map_add' x y := by apply ext <;> simp
  map_smul' r x := by apply ext <;> simp
  norm_map' x := by
    have h : ∀ θ : ℝ, ‖rotVec (mk x (0 : X)) θ‖ ^ 2 = ‖x‖ ^ 2 * Real.cos θ ^ 2 := fun θ => by
      simp only [rotVec, re_mk, im_mk, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    have h2 : ‖mk x (0 : X)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      simp only [h]
      rw [intervalIntegral.integral_const_mul, integral_cos_sq_turn]
      field_simp
    calc ‖mk x (0 : X)‖ = √(‖mk x (0 : X)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(‖x‖ ^ 2) := by rw [h2]
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

@[simp] theorem incl_apply (x : X) : incl x = mk x 0 := rfl

/-! ### The upper comparison and completeness -/

private lemma integral_abs_cos_mul_abs_sin :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * |Real.sin θ|) = 2 := by
  have hcont : Continuous fun θ : ℝ => |Real.cos θ| * |Real.sin θ| :=
    Real.continuous_cos.abs.mul Real.continuous_sin.abs
  have hper : Function.Periodic (fun θ : ℝ => |Real.cos θ| * |Real.sin θ|) (Real.pi / 2) := by
    intro θ
    simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg, mul_comm]
  have hq : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * |Real.sin θ|) = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun θ => Real.sin θ * Real.cos θ) fun θ hθ => ?_]
    · rw [integral_sin_mul_cos₁]
      simp
    · rw [Set.uIcc_of_le (by positivity)] at hθ
      have hc : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hs : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      simp only [abs_of_nonneg hc, abs_of_nonneg hs, mul_comm]
  have e : ∀ t : ℝ, (∫ θ in t..(t + Real.pi / 2), |Real.cos θ| * |Real.sin θ|) = 1 / 2 := by
    intro t
    rw [hper.intervalIntegral_add_eq t 0, zero_add]
    exact hq
  have q2 : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * |Real.sin θ|) = 1 / 2 := by
    have h := e (Real.pi / 2)
    rwa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
  have q3 : (∫ θ in Real.pi..(3 * Real.pi / 2), |Real.cos θ| * |Real.sin θ|) = 1 / 2 := by
    have h := e Real.pi
    rwa [show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at h
  have q4 : (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| * |Real.sin θ|) = 1 / 2 := by
    have h := e (3 * Real.pi / 2)
    rwa [show 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring] at h
  have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| * |Real.sin θ|)
      + (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| * |Real.sin θ|)
      + (∫ θ in Real.pi..(3 * Real.pi / 2), |Real.cos θ| * |Real.sin θ|)
      + (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| * |Real.sin θ|)
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * |Real.sin θ| := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
  rw [← hsplit, hq, q2, q3, q4]
  norm_num

/-- **Sharp upper comparison, integral form.** -/
theorem rotIntegral_le (p : RotComplex X) :
    rotIntegral p ≤ Real.pi * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2) + 4 * (‖p.re‖ * ‖p.im‖) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcs : Continuous fun θ : ℝ => |Real.cos θ| * |Real.sin θ| :=
    Real.continuous_cos.abs.mul Real.continuous_sin.abs
  have i1 : IntervalIntegrable (fun θ => ‖p.re‖ ^ 2 * Real.cos θ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable
      (fun θ => 2 * (‖p.re‖ * ‖p.im‖) * (|Real.cos θ| * |Real.sin θ|)) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul hcs).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => ‖p.im‖ ^ 2 * Real.sin θ ^ 2) MeasureTheory.volume 0
      (2 * Real.pi) := (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hstep : rotIntegral p
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖p.re‖ ^ 2 * Real.cos θ ^ 2
          + 2 * (‖p.re‖ * ‖p.im‖) * (|Real.cos θ| * |Real.sin θ|)
          + ‖p.im‖ ^ 2 * Real.sin θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hpi
      ((continuous_rotVec_sq p).intervalIntegrable _ _) ((i1.add i2).add i3) fun θ _ => ?_
    have h : ‖rotVec p θ‖ ≤ |Real.cos θ| * ‖p.re‖ + |Real.sin θ| * ‖p.im‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : ‖rotVec p θ‖ ^ 2 ≤ (|Real.cos θ| * ‖p.re‖ + |Real.sin θ| * ‖p.im‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have e : (|Real.cos θ| * ‖p.re‖ + |Real.sin θ| * ‖p.im‖) ^ 2
        = ‖p.re‖ ^ 2 * Real.cos θ ^ 2
          + 2 * (‖p.re‖ * ‖p.im‖) * (|Real.cos θ| * |Real.sin θ|)
          + ‖p.im‖ ^ 2 * Real.sin θ ^ 2 := by
      rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_turn, integral_sin_sq_turn,
    integral_abs_cos_mul_abs_sin] at hstep
  linarith

/-- **Sharp lower comparison.** The norm of the complexification dominates the norms of both
components. -/
theorem max_norm_le (p : RotComplex X) : max ‖p.re‖ ‖p.im‖ ≤ ‖p‖ :=
  max_le (norm_re_le_rotNorm p) (norm_im_le_rotNorm p)

/-- **Sharp upper comparison.** -/
theorem norm_le_sqrt (p : RotComplex X) :
    ‖p‖ ≤ √(1 + 2 / Real.pi) * √(‖p.re‖ ^ 2 + ‖p.im‖ ^ 2) := by
  have hsq : ‖p‖ ^ 2 ≤ (1 + 2 / Real.pi) * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2) := by
    have h := rotIntegral_le p
    have hab : 2 * (‖p.re‖ * ‖p.im‖) ≤ ‖p.re‖ ^ 2 + ‖p.im‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.re‖ - ‖p.im‖)]
    have hr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec p θ‖ ^ 2) = rotIntegral p := rfl
    rw [norm_sq_eq_integral, hr]
    have hgoal : (1 + 2 / Real.pi) * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2)
        = Real.pi⁻¹ * (Real.pi * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2) + 2 * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2)) := by
      field_simp
    rw [hgoal]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  calc ‖p‖ = √(‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((1 + 2 / Real.pi) * (‖p.re‖ ^ 2 + ‖p.im‖ ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = √(1 + 2 / Real.pi) * √(‖p.re‖ ^ 2 + ‖p.im‖ ^ 2) := Real.sqrt_mul (by positivity) _

theorem norm_le_two_mul_max (x y : X) : ‖mk x y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hx : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
  have hy : ‖y‖ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  have hM0 : 0 ≤ max ‖x‖ ‖y‖ := le_trans (norm_nonneg x) hx
  have hsq : ‖mk x y‖ ^ 2 ≤ (2 * max ‖x‖ ‖y‖) ^ 2 := by
    have h := rotIntegral_le (mk x y)
    simp only [re_mk, im_mk] at h
    have hr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖rotVec (mk x y) θ‖ ^ 2)
        = rotIntegral (mk x y) := rfl
    rw [norm_sq_eq_integral, hr]
    have hbd : rotIntegral (mk x y)
        ≤ Real.pi * (2 * max ‖x‖ ‖y‖ ^ 2) + 4 * max ‖x‖ ‖y‖ ^ 2 := by
      refine h.trans ?_
      have h1 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * max ‖x‖ ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      have h2 : 4 * (‖x‖ * ‖y‖) ≤ 4 * max ‖x‖ ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      nlinarith [Real.pi_pos]
    have h3 : Real.pi⁻¹ * rotIntegral (mk x y)
        ≤ Real.pi⁻¹ * (Real.pi * (2 * max ‖x‖ ‖y‖ ^ 2) + 4 * max ‖x‖ ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    have h4 : Real.pi⁻¹ * (Real.pi * (2 * max ‖x‖ ‖y‖ ^ 2) + 4 * max ‖x‖ ‖y‖ ^ 2)
        ≤ (2 * max ‖x‖ ‖y‖) ^ 2 := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt Real.pi_pos), one_mul]
      have h5 : Real.pi⁻¹ * (4 * max ‖x‖ ‖y‖ ^ 2) ≤ 2 * max ‖x‖ ‖y‖ ^ 2 := by
        rw [inv_mul_eq_div, div_le_iff₀ Real.pi_pos]
        nlinarith [sq_nonneg (max ‖x‖ ‖y‖)]
      nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The identity map from the product onto the complexification, as an additive homomorphism.
It is bi-Lipschitz by the two-sided comparison above. -/
def ofProdHom : (X × X) →+ RotComplex X where
  toFun p := mk p.1 p.2
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NormedSpace ℝ X] in
@[simp] theorem ofProdHom_apply (p : X × X) : ofProdHom p = mk p.1 p.2 := rfl

/-- **Completeness transfers to the rotational complexification.** -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (RotComplex X) := by
  have hup : ∀ p : X × X, ‖(ofProdHom : (X × X) →+ RotComplex X) p‖ ≤ 2 * ‖p‖ := by
    intro p
    simpa [Prod.norm_def] using norm_le_two_mul_max p.1 p.2
  have hlow : ∀ p : X × X,
      ‖p‖ ≤ ((1 : NNReal) : ℝ) * ‖(ofProdHom : (X × X) →+ RotComplex X) p‖ := by
    intro p
    have h := max_norm_le (mk p.1 p.2)
    simp only [re_mk, im_mk] at h
    simpa [Prod.norm_def] using h
  have hemb :=
    (AddMonoidHomClass.antilipschitz_of_bound (ofProdHom : (X × X) →+ RotComplex X)
      hlow).isUniformEmbedding
      (AddMonoidHomClass.uniformContinuous_of_bound (ofProdHom : (X × X) →+ RotComplex X) 2 hup)
  have hsurj :
      Function.Surjective ((ofProdHom : (X × X) →+ RotComplex X) : X × X → RotComplex X) :=
    fun q => ⟨(q.re, q.im), rfl⟩
  exact (hemb.isUniformInducing.completeSpace_congr hsurj).1 inferInstance

end Normed

end RotComplex

/-! ### The averaged sign inequality as a named property -/

/-- `Y` *has the averaged sign inequality with constant* `(k, β)`: for arbitrary `k` vectors the
sum over all sign patterns of the squared norm of the signed sum is at most
`2 ^ k * (1 - β) * k * ∑ i, ‖x i‖ ^ 2`.

This is the conclusion of `BConvexAverage.sum_norm_sq_signSum_le`, isolated as a property so that
it can be transported without a further application of `averageDefect`. -/
def HasSignAverageWith (Y : Type*) [NormedAddCommGroup Y] (k : ℕ) (β : ℝ) : Prop :=
  ∀ x : Fin k → Y, ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ^ 2
    ≤ 2 ^ k * (1 - β) * k * ∑ i, ‖x i‖ ^ 2

/-- **B-convexity implies the averaged sign inequality**, with `β = averageDefect k η`. -/
theorem hasSignAverageWith_of_isBConvexWith {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : ℕ} {η : ℝ} (h : IsBConvexWith Y k η) (hk : 0 < k) (hη : 0 ≤ η) :
    HasSignAverageWith Y k (averageDefect k η) :=
  fun x => sum_norm_sq_signSum_le h hk hη x

/-- The averaged sign inequality passes to functions on a finite type with the quadratic norm,
with the same constant. -/
theorem HasSignAverageWith.piLp {Y : Type*} [NormedAddCommGroup Y] {k : ℕ} {β : ℝ}
    (h : HasSignAverageWith Y k β) (Ω : Type*) [Fintype Ω] :
    HasSignAverageWith (PiLp 2 fun _ : Ω => Y) k β := by
  intro z
  have e : ∀ (θ : Fin k → ℤˣ) (ω : Ω), (∑ i, θ i • z i) ω = ∑ i, θ i • z i ω := fun θ ω => by
    simp [Units.smul_def]
  simp only [PiLp.norm_sq_eq_of_L2, e]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin k))), mul_sum]
  exact sum_le_sum fun ω _ => h fun i => z i ω

/-- **The averaged sign inequality implies B-convexity**, with the parameter halved. -/
theorem HasSignAverageWith.isBConvexWith {Y : Type*} [NormedAddCommGroup Y] {k : ℕ} {β : ℝ}
    (h : HasSignAverageWith Y k β) (hk : 0 < k) (hβ : β ≤ 1) : IsBConvexWith Y k (β / 2) := by
  intro z hz
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  by_contra hcon
  push Not at hcon
  have hpos : 0 ≤ (1 - β / 2) * k := mul_nonneg (by linarith) hk'.le
  have h1 : ∑ _θ : Fin k → ℤˣ, ((1 - β / 2) * (k : ℝ)) ^ 2
      < ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • z i‖ ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun θ _ => pow_lt_pow_left₀ (hcon θ) hpos two_ne_zero
  have h3 : ∑ i, ‖z i‖ ^ 2 ≤ k := by
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
          sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hz i)
      _ = k := by simp
  have h4 := h z
  have h5 : 2 ^ k * (1 - β) * k * ∑ i, ‖z i‖ ^ 2 ≤ 2 ^ k * (1 - β) * k * k := by
    have : 0 ≤ 1 - β := by linarith
    gcongr
  have h6 : (Fintype.card (Fin k → ℤˣ) : ℝ) = 2 ^ k := by simp
  rw [sum_const, card_univ, nsmul_eq_mul, h6] at h1
  have h7 : 2 ^ k * (1 - β) * k * k ≤ 2 ^ k * ((1 - β / 2) * (k : ℝ)) ^ 2 := by
    have hc : 1 - β ≤ (1 - β / 2) ^ 2 := by nlinarith [sq_nonneg β]
    calc 2 ^ k * (1 - β) * k * k = 2 ^ k * ((1 - β) * k ^ 2) := by ring
      _ ≤ 2 ^ k * ((1 - β / 2) ^ 2 * k ^ 2) := by gcongr
      _ = _ := by ring
  linarith

section Transfer

open RotComplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The averaged sign inequality is inherited by the rotational complexification**, with the
same constant. This is the inequality of `BConvexAverage` integrated over a full turn. -/
theorem HasSignAverageWith.rotComplex {k : ℕ} {β : ℝ} (h : HasSignAverageWith X k β) :
    HasSignAverageWith (RotComplex X) k β := by
  intro z
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have icont : ∀ p : RotComplex X, Continuous fun t => ‖rotVec p t‖ ^ 2 := continuous_rotVec_sq
  have hsq : ∀ p : RotComplex X,
      ‖p‖ ^ 2 = Real.pi⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖rotVec p t‖ ^ 2 := norm_sq_eq_integral
  set c : ℝ := 2 ^ k * (1 - β) * (k : ℝ) with hc
  have step1 : ∑ θ : Fin k → ℤˣ, ‖∑ i, θ i • z i‖ ^ 2
      = Real.pi⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ∑ θ : Fin k → ℤˣ, ‖rotVec (∑ i, θ i • z i) t‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum fun θ _ => (icont _).intervalIntegrable _ _, mul_sum]
    exact Finset.sum_congr rfl fun θ _ => hsq _
  have step2 : (∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ θ : Fin k → ℤˣ, ‖rotVec (∑ i, θ i • z i) t‖ ^ 2)
      ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), c * ∑ i, ‖rotVec (z i) t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi
      ((continuous_finsetSum _ fun θ _ => icont _).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_finsetSum _ fun i _ => icont _)).intervalIntegrable _ _)
      fun t _ => ?_
    simp only [rotVec_signSum]
    exact h fun i => rotVec (z i) t
  have step3 : (∫ t in (0 : ℝ)..(2 * Real.pi), c * ∑ i, ‖rotVec (z i) t‖ ^ 2)
      = c * ∑ i, ∫ t in (0 : ℝ)..(2 * Real.pi), ‖rotVec (z i) t‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => (icont _).intervalIntegrable _ _]
  have final : c * ∑ i, ‖z i‖ ^ 2
      = Real.pi⁻¹ * (c * ∑ i, ∫ t in (0 : ℝ)..(2 * Real.pi), ‖rotVec (z i) t‖ ^ 2) := by
    simp only [hsq, ← mul_sum]
    ring
  rw [step1, final]
  exact mul_le_mul_of_nonneg_left (step2.trans_eq step3) (by positivity)

omit [NormedSpace ℝ X] in
/-- The averaged gain `averageDefect k η` never exceeds one. -/
theorem averageDefect_le_one {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η) (hk : 0 < k)
    (hη : 0 ≤ η) : averageDefect k η ≤ 1 := by
  have h1 := h.le_one hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]
  nlinarith

/-- **Transfer of B-convexity to the rotational complexification.** If `X` is B-convex with
parameters `(k, η)`, then `RotComplex X` is B-convex with parameters
`(k, averageDefect k η / 2)`. The averaged gain `averageDefect` is applied only once, because the
averaged inequality, not the property, is transported. -/
theorem isBConvexWith_rotComplex {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η) (hk : 0 < k)
    (hη : 0 ≤ η) : IsBConvexWith (RotComplex X) k (averageDefect k η / 2) :=
  ((hasSignAverageWith_of_isBConvexWith h hk hη).rotComplex).isBConvexWith hk
    (averageDefect_le_one h hk hη)

/-- **Transfer of B-convexity to functions valued in the rotational complexification**, with the
same parameters `(k, averageDefect k η / 2)`: the averaged inequality is transported first to the
complexification and then to the quadratic sum, so that `averageDefect` is applied only once. This
is the form needed to feed the uniform defect of the Walsh–Poisson semigroup without loss. -/
theorem isBConvexWith_piLp_rotComplex {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η) (hk : 0 < k)
    (hη : 0 ≤ η) (Ω : Type*) [Fintype Ω] :
    IsBConvexWith (PiLp 2 fun _ : Ω => RotComplex X) k (averageDefect k η / 2) :=
  (((hasSignAverageWith_of_isBConvexWith h hk hη).rotComplex).piLp Ω).isBConvexWith hk
    (averageDefect_le_one h hk hη)

/-- **B-convexity transfers to the rotational complexification.** -/
theorem isBConvex_rotComplex (h : IsBConvex X) : IsBConvex (RotComplex X) := by
  obtain ⟨k, hk, η, hη, hX⟩ := h
  refine ⟨k, hk, averageDefect k η / 2, ?_, isBConvexWith_rotComplex hX hk hη.le⟩
  have := averageDefect_pos hk hη
  linarith

end Transfer

/-! ### Transfer of the first-order projection -/

namespace RotComplex

section Projection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Postcomposition of cube functions with the isometric embedding. -/
noncomputable def cubeIncl (m : ℕ) (f : CubeFun (Fin m) X) : CubeFun (Fin m) (RotComplex X) :=
  WithLp.toLp 2 fun δ => incl (f δ)

@[simp] theorem cubeIncl_apply (m : ℕ) (f : CubeFun (Fin m) X) (δ : SignCube (Fin m)) :
    cubeIncl m f δ = incl (f δ) := rfl

theorem norm_cubeIncl (m : ℕ) (f : CubeFun (Fin m) X) : ‖cubeIncl m f‖ = ‖f‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt
    (Finset.sum_congr rfl fun δ _ => by rw [cubeIncl_apply, incl.norm_map])

/-- The embedding commutes with the first-order projection, because the projection has real
coefficients. -/
theorem rademacherProjection_cubeIncl (m : ℕ) (f : CubeFun (Fin m) X) :
    rademacherProjection ℂ (Fin m) (RotComplex X) (cubeIncl m f)
      = cubeIncl m (rademacherProjection ℝ (Fin m) X f) := by
  ext ε
  have hc : ((2 : ℂ) ^ Fintype.card (Fin m))⁻¹
      = ((((2 : ℝ) ^ Fintype.card (Fin m))⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hterm : ∀ δ : SignCube (Fin m), (∑ i, ((ε i : ℤ) : ℂ) * ((δ i : ℤ) : ℂ))
      = (((∑ i, ((ε i : ℤ) : ℝ) * ((δ i : ℤ) : ℝ)) : ℝ) : ℂ) := fun δ => by push_cast; ring
  simp only [cubeIncl_apply, rademacherProjection_apply, map_smul, map_sum, hc, hterm,
    Complex.coe_smul]

/-- **The norm of the first-order projection over the reals is at most its norm on the
rotational complexification over the complex field.** -/
theorem norm_rademacherProjection_le (m : ℕ) :
    ‖rademacherProjection ℝ (Fin m) X‖ ≤ ‖rademacherProjection ℂ (Fin m) (RotComplex X)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  rw [← norm_cubeIncl m (rademacherProjection ℝ (Fin m) X f), ← rademacherProjection_cubeIncl,
    ← norm_cubeIncl m f]
  exact ContinuousLinearMap.le_opNorm _ _

end Projection

end RotComplex

/-! ### Independence of the scalar field -/

section ScalarField

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- The first-order projection over `𝕜` restricts to the first-order projection over the reals:
its coefficients are real. -/
theorem rademacherProjection_restrictScalars (m : ℕ) :
    (rademacherProjection 𝕜 (Fin m) X).restrictScalars ℝ = rademacherProjection ℝ (Fin m) X := by
  ext f ε
  show (rademacherProjection 𝕜 (Fin m) X f) ε = (rademacherProjection ℝ (Fin m) X f) ε
  rw [rademacherProjection_apply, rademacherProjection_apply,
    show ((2 : 𝕜) ^ Fintype.card (Fin m))⁻¹
      = algebraMap ℝ 𝕜 (((2 : ℝ) ^ Fintype.card (Fin m))⁻¹) by
      simp only [map_inv₀, map_pow, map_ofNat],
    algebraMap_smul]
  refine congrArg _ (Finset.sum_congr rfl fun δ _ => ?_)
  rw [show (∑ i, ((ε i : ℤ) : 𝕜) * ((δ i : ℤ) : 𝕜))
      = algebraMap ℝ 𝕜 (∑ i, ((ε i : ℤ) : ℝ) * ((δ i : ℤ) : ℝ)) by
      simp only [map_sum, map_mul, RCLike.ofReal_intCast],
    algebraMap_smul]

/-- **The norm of the first-order projection does not depend on the scalar field.** Hence no case
split on `𝕜` is needed anywhere. -/
theorem norm_rademacherProjection_eq_real (m : ℕ) :
    ‖rademacherProjection 𝕜 (Fin m) X‖ = ‖rademacherProjection ℝ (Fin m) X‖ := by
  rw [← rademacherProjection_restrictScalars (𝕜 := 𝕜) (X := X) m,
    ContinuousLinearMap.norm_restrictScalars]

/-- **Transfer of K-convexity from the complexification to an arbitrary scalar field.** -/
theorem isKConvexWith_of_rotComplex {K : ℝ} (h : IsKConvexWith ℂ (RotComplex X) K) :
    IsKConvexWith 𝕜 X K := fun m => by
  rw [norm_rademacherProjection_eq_real (𝕜 := 𝕜) (X := X) m]
  exact (RotComplex.norm_rademacherProjection_le m).trans (h m)

/-- **K-convexity of the complexification implies K-convexity over any scalar field.** -/
theorem isKConvex_of_rotComplex (h : IsKConvex ℂ (RotComplex X)) : IsKConvex 𝕜 X := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, isKConvexWith_of_rotComplex hK⟩

end ScalarField

end CosineNormGapAndPisier.RotationalComplexification
