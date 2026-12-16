/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.SectorBound
import CosineNormGapAndPisier.FirstChaosIsolation
import CosineNormGapAndPisier.RotationalComplexification

/-!
# B-convexity implies K-convexity, and Pisier's equivalence

This is the final assembly. `KConvexToBConvex` proved the easy direction, that a uniformly bounded
first-order projection forces B-convexity. Here the hard direction is composed out of the three
quantitative steps proved in the preceding modules, and the two directions are put together into
the equivalence

`IsBConvex X ↔ IsKConvex 𝕜 X`

for every normed space `X` over `𝕜 = ℝ` or `ℂ` (with no completeness assumption on `X`).

## The two assemblies

Over the **complex** scalars the composition is immediate: for a complex Banach space `Y` that is
B-convex with parameters `(k, η)`, `SectorBound.sectorBound_of_isBConvexWith` supplies verbatim the
hypothesis of `FirstChaosIsolation.norm_rademacherProjection_le_of_sectorBound`, and the two
compose into

`‖Rad₁‖ ≤ exp (π / tan φ₀) · M_*`,  `φ₀ = bConvexSectorAngle k η`,  `M_* = bConvexSectorConstant k η`

in every cube dimension, that is, `IsKConvexWith ℂ Y (kConvexBound k η)`.

Over an **arbitrary** scalar field the argument is run on the rotational complexification
`RotComplex X` of `RotationalComplexification`, which is a complex Banach space when `X` is a real
Banach space, which inherits B-convexity, and into which `X` embeds by a real linear isometry
commuting with the first-order projection. Two points of care:

* the transfer of B-convexity is taken in the form `isBConvexWith_piLp_rotComplex`, which
  transports the *averaged* sign inequality and therefore applies the averaging gain
  `averageDefect` only once. Its output,
  `IsBConvexWith (CubeFun ι (RotComplex X)) k (averageDefect k η / 2)`, is fed straight to
  `CommutingProjectionDefect.norm_one_sub_convex_pow_le` through the averaging representation
  `WalshPoissonSemigroup.noiseOperator_eq_average`. Going instead through
  `WalshPoissonSemigroup.norm_one_sub_noiseOperator_pow_le`, which starts from B-convexity of the
  *coefficient* space, would average a second time and replace `β = averageDefect k η / 2` by
  `averageDefect k β / 2`, a loss of a factor `4096` already at the parameters `(2, 1/2)`;
* with the loss-free transfer the resulting uniform bound for `(1 + P t)⁻¹` is
  `k 2 ^ (k-1) / (averageDefect k η / 2) = k 2 ^ k / averageDefect k η`, which is *exactly* the
  constant `oneAddInverseBound k η` of the complex case. Hence the half-plane resolvent bound, the
  sector half-angle, the sector constant and the final K-convexity constant of the general case
  are literally those of the complex case, in terms of the parameters `(k, η)` of `X` itself:
  no constant is lost in passing to the complexification.

## Main results

* `norm_rademacherProjection_le_of_isBConvexWith`, `isKConvexWith_of_isBConvexWith`,
  `isKConvex_of_isBConvex_complex`: the hard direction over `ℂ`;
* `norm_one_sub_noiseOperator_pow_le_of_cube`,
  `norm_inverse_one_add_walshPoisson_le_of_cube`: the uniform defect and the uniform bound for
  `(1 + P t)⁻¹` from B-convexity of the *cube* space, with no second averaging;
* `norm_rademacherProjection_rotComplex_le`: the hard direction for the complexification;
* `isBConvexWith_homog`, `isBConvexWith_completion`: preservation of `(k, η)`-B-convexity under
  uniform completion;
* `isKConvexWith_of_isBConvexWith_rclike`, `isKConvex_of_isBConvex`: the hard direction over an
  arbitrary scalar field `𝕜 = ℝ` or `ℂ`, without assuming completeness of `X`, and with the same
  explicit constant `kConvexBound k η`;
* `isBConvex_iff_isKConvex`: Pisier's equivalence for an arbitrary normed space over `ℝ` or `ℂ`.

## Eliminating completeness via the uniform completion

Within the analytic chain, completeness enters at one place only: the vertical-line Bromwich
representation of `SectorBound`, where an operator-valued integral is taken as a Bochner integral
on a complete space. Everything algebraic — the Walsh multiplier algebra, the quadratic sign-average
inequality, the uniform defect, the isolation identity, and the converse `isBConvex_of_isKConvex` —
is already free of completeness. To drop `[CompleteSpace X]` from the hard direction as well, we
lift `(k, η)`-B-convexity from `X` to its uniform completion `UniformSpace.Completion X` by
homogeneity and closedness of the finite union of the `2 ^ k` sign-shortening sets, apply the
Banach-space bound on `Completion X`, and pull `K`-convexity back to `X` along the isometric
inclusion `L²({±1}^m; X) ↪ L²({±1}^m; Completion X)` with no change in the constant
`kConvexBound k η`.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace CosineNormGapAndPisier.BConvexToKConvex

open BConvexAverage CommutingProjectionDefect WalshPoissonSemigroup NoiseComplexTime
open HalfPlaneResolvent SectorBound FirstChaosIsolation KConvexToBConvex
open RotationalComplexification
open UniformSpace

/-! ### The K-convexity constant -/

/-- The K-convexity constant produced by the hard direction from B-convexity with parameters
`(k, η)`: `exp (π / tan φ₀) · M_*` with `φ₀ = bConvexSectorAngle k η` the sector half-angle and
`M_* = bConvexSectorConstant k η` the sector constant of `SectorBound`. -/
noncomputable def kConvexBound (k : ℕ) (η : ℝ) : ℝ :=
  Real.exp (Real.pi / Real.tan (bConvexSectorAngle k η)) * bConvexSectorConstant k η

theorem kConvexBound_pos {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) : 0 < kConvexBound k η :=
  mul_pos (Real.exp_pos _) (bConvexSectorConstant_pos hk hη)

/-! ### The hard direction over the complex scalars -/

section ComplexScalars

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The hard direction over `ℂ`, in one cube dimension.** If a complex Banach space `Y` is
B-convex with parameters `(k, η)`, `k ≥ 1`, `η > 0`, then the first-order projection on
`Y`-valued functions on `{1, -1}^m` has norm at most `exp (π / tan φ₀) · M_*`, with
`φ₀ = bConvexSectorAngle k η` and `M_* = bConvexSectorConstant k η`; the bound is independent of
the dimension `m`. This is the composition of the sector bound with the isolation of the first
Walsh level. -/
theorem norm_rademacherProjection_le_of_isBConvexWith {k : ℕ} {η : ℝ} (hY : IsBConvexWith Y k η)
    (hk : 0 < k) (hη : 0 < η) (m : ℕ) :
    ‖rademacherProjection ℂ (Fin m) Y‖ ≤ kConvexBound k η :=
  norm_rademacherProjection_le_of_sectorBound m (bConvexSectorAngle_pos hk hη)
    (bConvexSectorAngle_lt_pi_div_two k η) (sectorBound_of_isBConvexWith hY hk hη m)

/-- **The hard direction over `ℂ`, quantitative form.** A complex Banach space that is B-convex
with parameters `(k, η)` is K-convex with the explicit constant `kConvexBound k η`. -/
theorem isKConvexWith_of_isBConvexWith {k : ℕ} {η : ℝ} (hY : IsBConvexWith Y k η) (hk : 0 < k)
    (hη : 0 < η) : IsKConvexWith ℂ Y (kConvexBound k η) :=
  fun m => norm_rademacherProjection_le_of_isBConvexWith hY hk hη m

/-- **The hard direction over `ℂ`.** A complex Banach space that is B-convex is K-convex. -/
theorem isKConvex_of_isBConvex_complex (hY : IsBConvex Y) : IsKConvex ℂ Y := by
  obtain ⟨k, hk, η, hη, hY⟩ := hY
  exact ⟨_, isKConvexWith_of_isBConvexWith hY hk hη⟩

end ComplexScalars

/-! ### The uniform defect from B-convexity of the cube space

The chain of `WalshPoissonSemigroup` and `HalfPlaneResolvent` starts from B-convexity of the
coefficient space `X` and passes to the cube space `CubeFun ι X` by a second application of the
averaging gain. For the complexification the averaged inequality is available on the cube space
already, so the second application is to be avoided; the following three lemmas re-enter the chain
at the cube space. The only new ingredient is that the products of the commuting coordinate
averaging projections, which carry the averaging representation of the noise operator, are
themselves contractive idempotents. -/

section Defect

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜 X) in
/-- The product of the coordinate averaging projections over a subset `A` of the coordinates:
the operator carried by the averaging representation `noiseOperator_eq_average`. -/
private noncomputable def coordProd (A : Finset ι) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  A.noncommProd (coordinateProjection 𝕜 X) fun i _ j _ _ => coordinateProjection_commute i j

private lemma coordProd_empty : coordProd 𝕜 X (∅ : Finset ι) = 1 := rfl

private lemma coordProd_insert {a : ι} {A : Finset ι} (ha : a ∉ A) :
    coordProd 𝕜 X (insert a A) = coordinateProjection 𝕜 X a * coordProd 𝕜 X A :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private lemma commute_coordinateProjection_coordProd (j : ι) (A : Finset ι) :
    Commute (coordinateProjection 𝕜 X j) (coordProd 𝕜 X A) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ => coordinateProjection_commute j i

private lemma commute_coordProd (A B : Finset ι) :
    Commute (coordProd 𝕜 X A) (coordProd 𝕜 X B) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (commute_coordinateProjection_coordProd i A).symm

private lemma isIdempotentElem_coordProd (A : Finset ι) :
    IsIdempotentElem (coordProd 𝕜 X A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    show coordProd 𝕜 X (∅ : Finset ι) * coordProd 𝕜 X ∅ = coordProd 𝕜 X ∅
    rw [coordProd_empty, one_mul]
  | insert a s ha ih =>
    have hc := commute_coordinateProjection_coordProd (𝕜 := 𝕜) (X := X) a s
    show coordProd 𝕜 X (insert a s) * coordProd 𝕜 X (insert a s) = coordProd 𝕜 X (insert a s)
    rw [coordProd_insert ha, hc.symm.mul_mul_mul_comm, (coordinateProjection_idem a).eq, ih.eq]

private lemma norm_coordProd_le_one (A : Finset ι) : ‖coordProd 𝕜 X A‖ ≤ 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [coordProd_empty]
    exact ContinuousLinearMap.norm_id_le
  | insert a s ha ih =>
    rw [coordProd_insert ha]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (norm_coordinateProjection_le a) ih (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))

/-- **Uniform defect from B-convexity of the cube space.** If the space `CubeFun ι X` of
`X`-valued functions on the sign cube is B-convex with parameters `(k, β)`, `k ≥ 1`, then
`‖(1 - noiseOperator 𝕜 ι X r) ^ k‖ ≤ 2 ^ k - β` for every `r ∈ [0, 1]`.

This is `WalshPoissonSemigroup.norm_one_sub_noiseOperator_pow_le` with the hypothesis moved from
the coefficient space to the cube space, so that the averaging gain `averageDefect` is not applied
a second time. -/
theorem norm_one_sub_noiseOperator_pow_le_of_cube {k : ℕ} (hk : 0 < k) {β : ℝ}
    (hB : IsBConvexWith (CubeFun ι X) k β) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ‖(1 - noiseOperator 𝕜 ι X (r : 𝕜)) ^ k‖ ≤ 2 ^ k - β := by
  have hop : noiseOperator 𝕜 ι X (r : 𝕜)
      = ∑ A : Finset ι, (((1 - r) ^ #A * r ^ #Aᶜ : ℝ) : 𝕜) • coordProd 𝕜 X A := by
    rw [noiseOperator_eq_average]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [show (((1 - r) ^ #A * r ^ #Aᶜ : ℝ) : 𝕜) = (1 - (r : 𝕜)) ^ #A * (r : 𝕜) ^ #Aᶜ by
      push_cast; ring]
    rfl
  rw [hop]
  exact norm_one_sub_convex_pow_le hk hB (coordProd 𝕜 X) (fun A B _ => commute_coordProd A B)
    (fun A => isIdempotentElem_coordProd A) (fun A => norm_coordProd_le_one A)
    (fun A => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _))
    (sum_weights (ι := ι) r)

/-- **Uniform bound for `(1 + P t)⁻¹` from B-convexity of the cube space.** If `CubeFun ι X` is
B-convex with parameters `(k, β)`, `k ≥ 1`, `β > 0`, then
`‖(1 + walshPoisson 𝕜 ι X t)⁻¹‖ ≤ k 2 ^ (k-1) / β` for every `t ≥ 0`. -/
theorem norm_inverse_one_add_walshPoisson_le_of_cube {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ : 0 < β)
    (hB : IsBConvexWith (CubeFun ι X) k β) {t : ℝ} (ht : 0 ≤ t) :
    ‖Ring.inverse (1 + walshPoisson 𝕜 ι X t)‖ ≤ (k : ℝ) * 2 ^ (k - 1) / β :=
  norm_inverse_one_add_le (𝕜 := 𝕜) ContinuousLinearMap.norm_id_le
    (norm_walshPoisson_le (𝕜 := 𝕜) (ι := ι) (X := X) ht)
    (Ring.inverse_mul_cancel _ (one_add_walshPoisson_inverse (𝕜 := 𝕜) (ι := ι) (X := X) t).1) hβ
    (norm_one_sub_noiseOperator_pow_le_of_cube hk hB (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)))

end Defect

/-! ### The hard direction through the rotational complexification -/

section Transfer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- With the loss-free transfer of B-convexity the bound for `(1 + P t)⁻¹` coming from the cube
space is exactly the constant `oneAddInverseBound k η` of the complex case. -/
private lemma inverse_bound_eq {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    (k : ℝ) * 2 ^ (k - 1) / (averageDefect k η / 2) = oneAddInverseBound k η := by
  have hβ : averageDefect k η ≠ 0 := (averageDefect_pos hk hη).ne'
  have h2 : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [oneAddInverseBound, h2]
  field_simp

/-- **The hard direction for the rotational complexification.** If a real Banach space `X` is
B-convex with parameters `(k, η)`, `k ≥ 1`, `η > 0`, then the first-order projection on
`RotComplex X`-valued functions on `{1, -1}^m` has norm at most `kConvexBound k η`, the *same*
constant as in the complex case at the parameters of `X`. -/
theorem norm_rademacherProjection_rotComplex_le {k : ℕ} {η : ℝ} (hX : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 < η) (m : ℕ) :
    ‖rademacherProjection ℂ (Fin m) (RotComplex X)‖ ≤ kConvexBound k η := by
  have hβ : 0 < averageDefect k η / 2 := half_pos (averageDefect_pos hk hη)
  have hB : IsBConvexWith (CubeFun (Fin m) (RotComplex X)) k (averageDefect k η / 2) :=
    isBConvexWith_piLp_rotComplex hX hk hη.le (SignCube (Fin m))
  have hinv : ∀ t : ℝ, 0 < t →
      ‖Ring.inverse (1 + walshPoisson ℂ (Fin m) (RotComplex X) t)‖ ≤ oneAddInverseBound k η :=
    fun _t ht => (norm_inverse_one_add_walshPoisson_le_of_cube hk hβ hB ht.le).trans_eq
      (inverse_bound_eq hk hη)
  have hres : ∀ lam : ℂ, 0 < lam.re →
      ‖lam‖ * ‖resolvent (Fin m) (RotComplex X) lam‖ ≤ halfPlaneResolventBound k η :=
    fun _lam hlam => norm_mul_norm_resolvent_le (oneAddInverseBound_pos hk hη) hinv hlam
  have hsector : ∀ z : ℂ, 0 < z.re → |z.im| ≤ Real.tan (bConvexSectorAngle k η) * z.re →
      ‖noiseSemigroup (Fin m) (RotComplex X) z‖ ≤ bConvexSectorConstant k η :=
    fun _z hz him => norm_noiseSemigroup_le_of_resolvent_bound
      (le_trans zero_le_one (one_le_halfPlaneResolventBound hk hη)) hres hz him
  exact norm_rademacherProjection_le_of_sectorBound m (bConvexSectorAngle_pos hk hη)
    (bConvexSectorAngle_lt_pi_div_two k η) hsector

end Transfer

/-! ### Lifting B-convexity to the uniform completion and the general scalar field -/

section CompletionLift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Homogeneous form of `(k, η)`-B-convexity.** For any `k`-tuple `x : Fin k → X`, some sign
choice `θ : Fin k → ℤˣ` satisfies `‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖` with respect to the
supremum norm `‖x‖ = sup_i ‖x i‖`. -/
theorem isBConvexWith_homog {k : ℕ} {η : ℝ} (h : IsBConvexWith X k η) (x : Fin k → X) :
    ∃ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
  · refine ⟨1, ?_⟩
    have hx : x = 0 := norm_eq_zero.mp h0.symm
    subst hx; simp
  · obtain ⟨θ, hθ⟩ := h (fun i => (‖x‖⁻¹ : ℝ) • x i) (fun i => by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one_of_le₀ (norm_le_pi_norm x i) h0.le)
    refine ⟨θ, ?_⟩
    have e : ∑ i, θ i • ((‖x‖⁻¹ : ℝ) • x i) = (‖x‖⁻¹ : ℝ) • ∑ i, θ i • x i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h0] at hθ
    linarith

/-- **Preservation of `(k, η)`-B-convexity under uniform completion.** Because the `2 ^ k` sign
choices form a finite set, the union of `{x | ‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖}` over all
`θ : Fin k → ℤˣ` is closed in `Fin k → Completion X` and contains the dense image of `Fin k → X`. -/
theorem isBConvexWith_completion {k : ℕ} {η : ℝ} (hk : 0 < k)
    (h : IsBConvexWith X k η) : IsBConvexWith (Completion X) k η := by
  have key : ∀ x : Fin k → Completion X, x ∈ ⋃ θ : Fin k → ℤˣ,
      {x : Fin k → Completion X | ‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖} := by
    intro x
    have hcl : IsClosed (⋃ θ : Fin k → ℤˣ,
        {x : Fin k → Completion X | ‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖}) := by
      refine isClosed_iUnion_of_finite fun θ => isClosed_le ?_ (by fun_prop)
      refine Continuous.norm (continuous_finsetSum _ fun i _ => ?_)
      rcases Int.units_eq_one_or (θ i) with hi | hi <;> rw [hi] <;> simp <;> fun_prop
    have hd : DenseRange (fun (x : Fin k → X) (i : Fin k) => (x i : Completion X)) :=
      DenseRange.piMap fun _ => Completion.denseRange_coe
    refine hd.induction_on (p := fun x => x ∈ ⋃ θ : Fin k → ℤˣ,
      {x : Fin k → Completion X | ‖∑ i, θ i • x i‖ ≤ (1 - η) * k * ‖x‖}) x hcl fun a => ?_
    obtain ⟨θ, hθ⟩ := isBConvexWith_homog h a
    refine Set.mem_iUnion.mpr ⟨θ, ?_⟩
    have e : ∑ i, θ i • (a i : Completion X) = ((∑ i, θ i • a i : X) : Completion X) := by
      have : ∀ i, θ i • (a i : Completion X) = ((θ i • a i : X) : Completion X) := fun i => by
        rcases Int.units_eq_one_or (θ i) with hi | hi <;> rw [hi]
        · simp
        · simpa using (Completion.coe_neg (a i)).symm
      simp only [this]
      exact (map_sum (Completion.toComplₗᵢ (𝕜 := ℝ) (E := X)) _ _).symm
    have n : ‖fun i => (a i : Completion X)‖ = ‖a‖ := by
      simp [Pi.norm_def]
    simp only [Set.mem_ofPred_eq]
    rw [e, Completion.norm_coe, n]; exact hθ
  intro x hx
  obtain ⟨θ, hθ⟩ := Set.mem_iUnion.mp (key x)
  refine ⟨θ, hθ.trans ?_⟩
  have h1 : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hx
  have h2 : 0 ≤ (1 - η) * k := mul_nonneg (by linarith [h.le_one hk]) (Nat.cast_nonneg k)
  nlinarith

end CompletionLift

section ScalarField

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isKConvexWith_of_isBConvexWith_complete [CompleteSpace X] {k : ℕ} {η : ℝ}
    (hX : IsBConvexWith X k η) (hk : 0 < k) (hη : 0 < η) :
    IsKConvexWith 𝕜 X (kConvexBound k η) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := ⟨fun x y z => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  exact isKConvexWith_of_rotComplex
    (fun m => norm_rademacherProjection_rotComplex_le hX hk hη m)

/-- **The hard direction, quantitative form.** Any normed space over `𝕜 = ℝ` or `ℂ` (complete or
not) that is B-convex with parameters `(k, η)`, `k ≥ 1`, `η > 0`, is K-convex with the explicit
constant

`kConvexBound k η = exp (π / tan φ₀) · M_*`,
`φ₀ = arctan (1 / (2 (1 + M)))`, `M_* = 2 e M ^ 2`, `M = 1 + 2 π k 2 ^ k / averageDefect k η`.

The constant depends only on `(k, η)`: not on the scalar field, not on the cube dimension, and not
on the space or its completeness. -/
theorem isKConvexWith_of_isBConvexWith_rclike {k : ℕ} {η : ℝ} (hX : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 < η) : IsKConvexWith 𝕜 X (kConvexBound k η) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hCompl : IsKConvexWith 𝕜 (Completion X) (kConvexBound k η) :=
    isKConvexWith_of_isBConvexWith_complete (isBConvexWith_completion hk hX) hk hη
  intro m
  have hK0 : 0 ≤ kConvexBound k η := (kConvexBound_pos hk hη).le
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun f => ?_
  let J : CubeFun (Fin m) X → CubeFun (Fin m) (Completion X) := fun f =>
    WithLp.toLp 2 fun ε => (f ε : Completion X)
  have hJ : ∀ f, ‖J f‖ = ‖f‖ := fun f => by
    simp [J, PiLp.norm_eq_of_L2, Completion.norm_coe]
  have hc : rademacherProjection 𝕜 (Fin m) (Completion X) (J f)
      = J (rademacherProjection 𝕜 (Fin m) X f) := by
    ext ε
    simp only [J, rademacherProjection_apply]
    have := (map_sum (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := X))
      (fun δ => (∑ i, ((ε i : ℤ) : 𝕜) * ((δ i : ℤ) : 𝕜)) • f δ) Finset.univ)
    simp only [Completion.coe_toComplₗᵢ, Completion.coe_smul] at this
    rw [Completion.coe_smul, this]
  calc ‖rademacherProjection 𝕜 (Fin m) X f‖
      = ‖rademacherProjection 𝕜 (Fin m) (Completion X) (J f)‖ := by rw [hc, hJ]
    _ ≤ kConvexBound k η * ‖J f‖ := ContinuousLinearMap.le_of_opNorm_le _ (hCompl m) _
    _ = kConvexBound k η * ‖f‖ := by rw [hJ]

/-- **The hard direction of Pisier's theorem.** Any normed space over `𝕜 = ℝ` or `ℂ` that is
B-convex is K-convex. -/
theorem isKConvex_of_isBConvex (h : IsBConvex X) : IsKConvex 𝕜 X := by
  obtain ⟨k, hk, η, hη, hX⟩ := h
  exact ⟨_, isKConvexWith_of_isBConvexWith_rclike hX hk hη⟩

end ScalarField

/-! ### Pisier's equivalence -/

/-- **The easy direction of Pisier's theorem**, restated here to record that a K-convex normed
space is B-convex. -/
theorem isBConvex_of_isKConvex (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (h : IsKConvex 𝕜 X) : IsBConvex X :=
  h.isBConvex

/-- **Pisier's theorem.** For any normed space `X` over `𝕜 = ℝ` or `ℂ` (with no completeness
assumption), B-convexity and K-convexity are equivalent: the space admits, for some `k ≥ 1` and
`η > 0`, a sign choice shortening every `k`-tuple of unit vectors by the factor `1 - η`, if and
only if the first-order projections on `X`-valued functions on the sign cubes `{1, -1}^m` are
bounded uniformly in `m`. -/
theorem isBConvex_iff_isKConvex (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsBConvex X ↔ IsKConvex 𝕜 X :=
  ⟨fun h => isKConvex_of_isBConvex h, fun h => h.isBConvex⟩

end CosineNormGapAndPisier.BConvexToKConvex
