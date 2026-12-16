/-
Copyright (c) 2026 Dmitry Serikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CosineNormGapAndPisier.CommutingProjectionDefect

/-!
# The Walsh–Poisson semigroup on vector-valued functions on the sign cube

Let `ι` be a finite type and `X` a normed space over `𝕜 = ℝ` or `ℂ`. Functions from the sign cube
`ι → ℤˣ` to `X` carry the quadratic norm of `PiLp 2`. The Walsh function of `S ⊆ ι` is
`walsh S ε = ∏ i ∈ S, ε i`, and `walshProjection 𝕜 X S` is the corresponding spectral projection
`f ↦ walsh S · 2 ^ (-|ι|) ∑ δ, walsh S δ • f δ`.

The operator `noiseOperator 𝕜 ι X r = ∑ S, r ^ |S| • walshProjection 𝕜 X S` is defined for every
scalar `r`, and `walshPoisson 𝕜 ι X t` is the case `r = exp (-t)`.

Main results:
* the projections are idempotent, mutually annihilating, and sum to the identity;
* `walshPoisson` is a semigroup and multiplies `walsh S · x` by `exp (-t) ^ |S|`;
* for `0 ≤ r ≤ 1` the operator `noiseOperator 𝕜 ι X r` is a convex combination of products of the
  commuting coordinate averaging projections, with weights `(1 - r) ^ |A| * r ^ |Aᶜ|`; in
  particular it is a contraction;
* if `X` is B-convex with parameters `(k, η)`, `k ≥ 1`, `η ≥ 0`, and `β = averageDefect k η`, then
  `‖(1 - walshPoisson 𝕜 ι X t) ^ k‖ ≤ 2 ^ k - β / 2` for all `t ≥ 0` and all finite `ι`;
* if moreover `η > 0`, then `1 + walshPoisson 𝕜 ι X t` is invertible and its inverse has norm at
  most `k * 2 ^ k / β`, for all `t ≥ 0` and all finite `ι`.

Neither completeness of `X` nor a complex scalar field is needed for these statements.
-/

open Finset

namespace CosineNormGapAndPisier.WalshPoissonSemigroup

open BConvexAverage CommutingProjectionDefect

/-- The sign cube `{1, -1}^ι`. -/
abbrev SignCube (ι : Type*) : Type _ := ι → ℤˣ

/-- `X`-valued functions on the sign cube, with the quadratic norm. -/
abbrev CubeFun (ι X : Type*) [Fintype ι] : Type _ := PiLp 2 fun _ : SignCube ι => X

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-! ### Walsh functions and their projections -/

/-- The Walsh function of a finite set `S` of coordinates. -/
def walsh (S : Finset ι) (ε : SignCube ι) : ℤˣ := ∏ i ∈ S, ε i

omit [Fintype ι] in
/-- Walsh functions are multiplicative. -/
theorem walsh_mul (S : Finset ι) (ε δ : SignCube ι) : walsh S (ε * δ) = walsh S ε * walsh S δ := by
  simp [walsh, prod_mul_distrib]

/-- The Walsh function of `S` multiplied by the vector `x`. -/
noncomputable def walshFunction (S : Finset ι) (x : X) : CubeFun ι X :=
  WithLp.toLp 2 fun ε => walsh S ε • x

/-- Values of a vector-valued Walsh function. -/
@[simp] theorem walshFunction_apply (S : Finset ι) (x : X) (ε : SignCube ι) :
    walshFunction S x ε = walsh S ε • x := rfl

/-- The continuous linear operator on vector-valued functions with a given scalar kernel. -/
noncomputable def ofKernel [DecidableEq ι] (K : SignCube ι → SignCube ι → 𝕜) :
    CubeFun ι X →L[𝕜] CubeFun ι X :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : SignCube ι => X).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun ε => ∑ δ, K ε δ • ContinuousLinearMap.proj (R := 𝕜) δ) ∘L
      (PiLp.continuousLinearEquiv 2 𝕜 fun _ : SignCube ι => X).toContinuousLinearMap

/-- Action of an operator given by a kernel. -/
@[simp] theorem ofKernel_apply [DecidableEq ι] (K : SignCube ι → SignCube ι → 𝕜) (f : CubeFun ι X)
    (ε : SignCube ι) : ofKernel K f ε = ∑ δ, K ε δ • f δ := by
  simp [ofKernel]

variable [DecidableEq ι]

variable (𝕜 X) in
/-- The projection onto the multiples of the Walsh function of `S`:
`f ↦ walsh S · 2 ^ (-|ι|) ∑ δ, walsh S δ • f δ`. -/
noncomputable def walshProjection (S : Finset ι) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  ofKernel fun ε δ => (2 ^ Fintype.card ι)⁻¹ * ((walsh S ε : ℤ) : 𝕜) * ((walsh S δ : ℤ) : 𝕜)

/-- Formula for the Walsh projection. -/
theorem walshProjection_apply (S : Finset ι) (f : CubeFun ι X) (ε : SignCube ι) :
    walshProjection 𝕜 X S f ε
      = walsh S ε • ((2 ^ Fintype.card ι : 𝕜)⁻¹ • ∑ δ, walsh S δ • f δ) := by
  simp only [walshProjection, ofKernel_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_sum,
    smul_smul]
  exact sum_congr rfl fun δ _ => by congr 1; ring

/-- A Walsh function is fixed by its own projection. -/
theorem walshProjection_walshFunction (S : Finset ι) (x : X) :
    walshProjection 𝕜 X S (walshFunction S x) = walshFunction S x := by
  ext ε
  have : ∀ δ : SignCube ι, walsh S δ • walshFunction S x δ = x := fun δ => by
    rw [walshFunction_apply, smul_smul, Int.units_mul_self, one_smul]
  rw [walshProjection_apply, sum_congr rfl fun δ _ => this δ, sum_const, card_univ,
    walshFunction_apply]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  simp

variable (𝕜 ι X) in
/-- The Walsh multiplier with symbol `r ^ |S|`. -/
noncomputable def noiseOperator (r : 𝕜) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  ∑ S : Finset ι, r ^ #S • walshProjection 𝕜 X S

variable (𝕜 ι X) in
/-- The Walsh–Poisson semigroup: the Walsh multiplier with symbol `exp (-t) ^ |S|`. -/
noncomputable def walshPoisson (t : ℝ) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  noiseOperator 𝕜 ι X (Real.exp (-t) : 𝕜)

variable (𝕜 ι X) in
/-- The first-order projection: the sum of the Walsh projections over all sets with exactly one
element. -/
noncomputable def rademacherProjection : CubeFun ι X →L[𝕜] CubeFun ι X :=
  ∑ S ∈ powersetCard 1 (univ : Finset ι), walshProjection 𝕜 X S

/-- The first-order projection as a sum over coordinates. -/
theorem rademacherProjection_eq_sum :
    rademacherProjection 𝕜 ι X = ∑ i : ι, walshProjection 𝕜 X {i} := by
  simp [rademacherProjection, powersetCard_one]

/-- Formula for the first-order projection: its kernel is `2 ^ (-|ι|) ∑ i, ε i * δ i`. -/
theorem rademacherProjection_apply (f : CubeFun ι X) (ε : SignCube ι) :
    rademacherProjection 𝕜 ι X f ε
      = (2 ^ Fintype.card ι : 𝕜)⁻¹ • ∑ δ, (∑ i, ((ε i : ℤ) : 𝕜) * ((δ i : ℤ) : 𝕜)) • f δ := by
  have e : rademacherProjection 𝕜 ι X f ε = ∑ i : ι, walshProjection 𝕜 X {i} f ε := by
    simp [rademacherProjection_eq_sum, _root_.sum_apply]
  simp only [e, walshProjection, ofKernel_apply, walsh, prod_singleton, sum_smul, smul_sum,
    smul_smul, mul_assoc]
  exact sum_comm

/-! ### Translations and the group algebra -/

variable (𝕜 X) in
/-- Translation of functions on the sign cube by `δ`. -/
noncomputable def translation (δ : SignCube ι) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  (PiLp.continuousLinearEquiv 2 𝕜 fun _ : SignCube ι => X).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun ε => ContinuousLinearMap.proj (R := 𝕜) (ε * δ)) ∘L
      (PiLp.continuousLinearEquiv 2 𝕜 fun _ : SignCube ι => X).toContinuousLinearMap

omit [DecidableEq ι] in
/-- Values of a translated function. -/
@[simp] theorem translation_apply (δ : SignCube ι) (f : CubeFun ι X) (ε : SignCube ι) :
    translation 𝕜 X δ f ε = f (ε * δ) := rfl

/-- Translations preserve the quadratic norm. -/
theorem norm_translation_apply (δ : SignCube ι) (f : CubeFun ι X) :
    ‖translation 𝕜 X δ f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [PiLp.norm_sq_eq_of_L2, translation_apply]
  exact Equiv.sum_comp (Equiv.mulRight δ) fun ε => ‖f ε‖ ^ 2

/-- Translations are contractions. -/
theorem norm_translation_le (δ : SignCube ι) : ‖translation 𝕜 X δ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [norm_translation_apply, one_mul]

variable (𝕜 ι X) in
/-- Translations as a homomorphism from the sign cube to the operators. -/
noncomputable def translationHom : SignCube ι →* (CubeFun ι X →L[𝕜] CubeFun ι X) where
  toFun := translation 𝕜 X
  map_one' := by ext f ε; simp
  map_mul' δ δ' := by
    ext f ε
    change f (ε * (δ * δ')) = f (ε * δ * δ')
    rw [mul_assoc]

variable (𝕜 ι X) in
/-- The action of the group algebra of the sign cube by convolution operators. -/
noncomputable def convolution :
    MonoidAlgebra 𝕜 (SignCube ι) →ₐ[𝕜] (CubeFun ι X →L[𝕜] CubeFun ι X) :=
  MonoidAlgebra.lift 𝕜 _ _ (translationHom 𝕜 ι X)

private lemma convolution_single (δ : SignCube ι) (c : 𝕜) :
    convolution 𝕜 ι X (MonoidAlgebra.single δ c) = c • translation 𝕜 X δ := by
  simp [convolution, translationHom]

private lemma convolution_sum_apply (a : SignCube ι → 𝕜) (f : CubeFun ι X) (ε : SignCube ι) :
    convolution 𝕜 ι X (∑ δ, MonoidAlgebra.single δ (a δ)) f ε = ∑ δ, a δ • f (ε * δ) := by
  simp [map_sum, convolution_single, _root_.sum_apply]

private lemma prod_sum_single (c : ι → ℤˣ → 𝕜) :
    ∏ i, ∑ u : ℤˣ, MonoidAlgebra.single (Pi.mulSingle i u : SignCube ι) (c i u)
      = ∑ δ : SignCube ι, MonoidAlgebra.single δ (∏ i, c i (δ i)) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun δ _ => ?_
  rw [MonoidAlgebra.prod_single, univ_prod_mulSingle]

variable (𝕜) in
/-- The element of the group algebra acting as the average over the `i`-th coordinate. -/
private noncomputable def avg (i : ι) : MonoidAlgebra 𝕜 (SignCube ι) :=
  ∑ u : ℤˣ, MonoidAlgebra.single (Pi.mulSingle i u) (1 / 2)

private lemma sum_units {M : Type*} [AddCommMonoid M] (g : ℤˣ → M) : ∑ u, g u = g 1 + g (-1) := by
  rw [UnitsInt.univ, sum_pair (by decide)]

omit [Fintype ι] in
private lemma one_sub_avg (i : ι) : 1 - avg 𝕜 i
    = ∑ u : ℤˣ, MonoidAlgebra.single (Pi.mulSingle i u) (((u : ℤ) : 𝕜) / 2) := by
  have h : (1 : MonoidAlgebra 𝕜 (SignCube ι))
      = MonoidAlgebra.single 1 (1 / 2) + MonoidAlgebra.single 1 (1 / 2) := by
    rw [← MonoidAlgebra.single_add, MonoidAlgebra.one_def]; norm_num
  simp only [avg, sum_units, Pi.mulSingle_one]
  rw [h]
  have h2 : (((-1 : ℤˣ) : ℤ) : 𝕜) / 2 = -(1 / 2) := by norm_num
  have h3 : (((1 : ℤˣ) : ℤ) : 𝕜) / 2 = 1 / 2 := by norm_num
  rw [h2, h3, MonoidAlgebra.single_neg]
  abel

omit [Fintype ι] in
private lemma avg_idem (i : ι) : IsIdempotentElem (avg 𝕜 i) := by
  have h : (Pi.mulSingle i (-1) : SignCube ι) * Pi.mulSingle i (-1) = 1 := by
    rw [← Pi.mulSingle_mul]; simp
  simp only [IsIdempotentElem, avg, sum_units, Pi.mulSingle_one, mul_add, add_mul,
    MonoidAlgebra.single_mul_single, h, one_mul, mul_one]
  rw [add_comm (MonoidAlgebra.single (Pi.mulSingle i (-1)) _) (MonoidAlgebra.single 1 _),
    add_add_add_comm, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  norm_num

variable (𝕜 X) in
/-- The averaging projection in the `i`-th coordinate:
`f ↦ (f ε + f (ε with the i-th sign reversed)) / 2`. -/
noncomputable def coordinateProjection (i : ι) : CubeFun ι X →L[𝕜] CubeFun ι X :=
  (1 / 2 : 𝕜) • (1 + translation 𝕜 X (Pi.mulSingle i (-1)))

/-- Formula for the coordinate averaging projection. -/
theorem coordinateProjection_apply (i : ι) (f : CubeFun ι X) (ε : SignCube ι) :
    coordinateProjection 𝕜 X i f ε = (1 / 2 : 𝕜) • (f ε + f (ε * Pi.mulSingle i (-1))) := rfl

private lemma convolution_avg (i : ι) :
    convolution 𝕜 ι X (avg 𝕜 i) = coordinateProjection 𝕜 X i := by
  have h : translation 𝕜 X (1 : SignCube ι) = 1 := (translationHom 𝕜 ι X).map_one
  simp only [avg, sum_units, Pi.mulSingle_one, map_add, convolution_single, h,
    coordinateProjection, smul_add]

/-- Coordinate averaging projections are idempotent. -/
theorem coordinateProjection_idem (i : ι) : IsIdempotentElem (coordinateProjection 𝕜 X i) := by
  rw [← convolution_avg]
  exact (avg_idem i).map _

/-- Coordinate averaging projections commute. -/
theorem coordinateProjection_commute (i j : ι) :
    Commute (coordinateProjection 𝕜 X i) (coordinateProjection 𝕜 X j) := by
  rw [← convolution_avg, ← convolution_avg]
  exact (Commute.all _ _).map _

/-- Coordinate averaging projections are contractions. -/
theorem norm_coordinateProjection_le (i : ι) : ‖coordinateProjection 𝕜 X i‖ ≤ 1 := by
  have h1 : ‖(1 : CubeFun ι X →L[𝕜] CubeFun ι X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h0 : ‖translation 𝕜 X (Pi.mulSingle i (-1) : SignCube ι)‖ ≤ 1 := norm_translation_le _
  have h2 : ‖(1 : CubeFun ι X →L[𝕜] CubeFun ι X) + translation 𝕜 X (Pi.mulSingle i (-1))‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith)
  rw [coordinateProjection, norm_smul]
  have h3 : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by simp
  rw [h3]
  linarith

/-! ### Products of complementary idempotents -/

section Idempotents

variable {R : Type*} [CommRing R] [Algebra 𝕜 R] (e : ι → R)

private noncomputable def block (S : Finset ι) : R := (∏ i ∈ S, (1 - e i)) * ∏ i ∈ Sᶜ, e i

private noncomputable def noise (r : 𝕜) : R := ∏ i, (r • (1 - e i) + e i)

private lemma noise_eq_sum (r : 𝕜) : noise e r = ∑ S : Finset ι, r ^ #S • block e S := by
  rw [noise, prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [block, compl_eq_univ_sdiff]
  simp only [Algebra.smul_def, prod_mul_distrib, prod_const, map_pow, mul_assoc]

omit [DecidableEq ι] in
private lemma noise_one : noise e (1 : 𝕜) = 1 := by simp [noise]

private lemma sum_block : ∑ S : Finset ι, block e S = 1 := by
  have h := prod_add (fun i => 1 - e i) e (univ : Finset ι)
  simpa [block, compl_eq_univ_sdiff] using h.symm

variable {e}

omit [DecidableEq ι] in
private lemma noise_mul (he : ∀ i, IsIdempotentElem (e i)) (r s : 𝕜) :
    noise e r * noise e s = noise e (r * s) := by
  rw [noise, noise, noise, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h := (he i).eq
  simp only [Algebra.smul_def, map_mul]
  linear_combination (algebraMap 𝕜 R r * algebraMap 𝕜 R s - algebraMap 𝕜 R r
    - algebraMap 𝕜 R s + 1) * h

private lemma noise_mul_block (he : ∀ i, IsIdempotentElem (e i)) (r : 𝕜) (S : Finset ι) :
    noise e r * block e S = r ^ #S • block e S := by
  have h1 : ∏ i ∈ S, ((r • (1 - e i) + e i) * (1 - e i)) = r ^ #S • ∏ i ∈ S, (1 - e i) := by
    have : ∀ i ∈ S, (r • (1 - e i) + e i) * (1 - e i) = algebraMap 𝕜 R r * (1 - e i) := by
      intro i _
      rw [Algebra.smul_def]
      linear_combination (algebraMap 𝕜 R r - 1) * (he i).eq
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, Algebra.smul_def, map_pow]
  have h2 : ∏ i ∈ Sᶜ, ((r • (1 - e i) + e i) * e i) = ∏ i ∈ Sᶜ, e i := by
    refine prod_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    linear_combination (1 - algebraMap 𝕜 R r) * (he i).eq
  rw [noise, ← prod_mul_prod_compl S, block, mul_mul_mul_comm, ← prod_mul_distrib,
    ← prod_mul_distrib, h1, h2, smul_mul_assoc]

private lemma block_mul_block_of_mem (he : ∀ i, IsIdempotentElem (e i)) {S T : Finset ι} {i : ι}
    (hS : i ∈ S) (hT : i ∉ T) : block e S * block e T = 0 := by
  have h : (1 - e i) * e i = 0 := by linear_combination -(he i).eq
  rw [block, block, ← mul_prod_erase S _ hS, ← mul_prod_erase Tᶜ _ (mem_compl.2 hT)]
  linear_combination ((∏ j ∈ S.erase i, (1 - e j)) * (∏ j ∈ Sᶜ, e j) * (∏ j ∈ T, (1 - e j))
    * ∏ j ∈ Tᶜ.erase i, e j) * h

private lemma block_mul_block_of_ne (he : ∀ i, IsIdempotentElem (e i)) {S T : Finset ι}
    (h : S ≠ T) : block e S * block e T = 0 := by
  by_cases hST : S ⊆ T
  · obtain ⟨i, hT, hS⟩ := not_subset.1 fun hTS => h (hST.antisymm hTS)
    rw [mul_comm]
    exact block_mul_block_of_mem he hT hS
  · obtain ⟨i, hS, hT⟩ := not_subset.1 hST
    exact block_mul_block_of_mem he hS hT

private lemma block_idem (he : ∀ i, IsIdempotentElem (e i)) (S : Finset ι) :
    block e S * block e S = block e S := by
  have h := congrArg (block e S * ·) (sum_block e)
  simp only [mul_sum, mul_one] at h
  rwa [sum_eq_single S (fun T _ hT => block_mul_block_of_ne he (Ne.symm hT))
    (fun h => absurd (mem_univ _) h)] at h

variable (e) in
private lemma noise_eq_average (r : 𝕜) :
    noise e r = ∑ A : Finset ι, ((1 - r) ^ #A * r ^ #Aᶜ) • ∏ i ∈ A, e i := by
  have h : ∀ i, r • (1 - e i) + e i = (1 - r) • e i + r • (1 : R) := fun i => by
    rw [smul_sub, sub_smul, one_smul]; abel
  simp_rw [noise, h]
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [compl_eq_univ_sdiff]
  simp only [Algebra.smul_def, prod_mul_distrib, prod_const, map_pow, map_mul, mul_one]
  ring

private lemma noise_resolvent (he : ∀ i, IsIdempotentElem (e i)) {r : 𝕜}
    (hr : ∀ n : ℕ, 1 + r ^ n ≠ 0) :
    (1 + noise e r) * ∑ S : Finset ι, (1 + r ^ #S)⁻¹ • block e S = 1 := by
  rw [mul_sum]
  refine (sum_congr rfl fun S _ => ?_).trans (sum_block e)
  have h : (1 + noise e r) * block e S = (1 + r ^ #S) • block e S := by
    rw [add_mul, one_mul, noise_mul_block he, add_smul, one_smul]
  rw [mul_smul_comm, h, smul_smul, inv_mul_cancel₀ (hr _), one_smul]

end Idempotents

/-! ### Identification of the Walsh multipliers -/

private lemma block_avg (S : Finset ι) : block (avg 𝕜) S = ∑ δ : SignCube ι,
    MonoidAlgebra.single δ ((2 ^ Fintype.card ι : 𝕜)⁻¹ * ((walsh S δ : ℤ) : 𝕜)) := by
  have h1 : block (avg 𝕜) S = ∏ i, ∑ u : ℤˣ, MonoidAlgebra.single (Pi.mulSingle i u)
      (1 / 2 * if i ∈ S then ((u : ℤ) : 𝕜) else 1) := by
    rw [block, ← prod_mul_prod_compl S]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      rw [one_sub_avg]
      refine sum_congr rfl fun u _ => ?_
      rw [ite_eq_left hi]; congr 1; ring
    · refine prod_congr rfl fun i hi => ?_
      rw [avg]
      refine sum_congr rfl fun u _ => ?_
      rw [ite_eq_right (mem_compl.1 hi), mul_one]
  rw [h1, prod_sum_single fun i u => 1 / 2 * if i ∈ S then ((u : ℤ) : 𝕜) else 1]
  refine sum_congr rfl fun δ _ => ?_
  congr 1
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, walsh]
  push_cast
  rw [one_div, inv_pow]

private lemma convolution_block (S : Finset ι) :
    convolution 𝕜 ι X (block (avg 𝕜) S) = walshProjection 𝕜 X S := by
  ext f ε
  rw [block_avg, convolution_sum_apply, walshProjection, ofKernel_apply]
  refine Eq.trans (sum_congr rfl fun δ _ => ?_) (Equiv.sum_comp (Equiv.mulLeft ε) fun δ =>
    ((2 ^ Fintype.card ι : 𝕜)⁻¹ * ((walsh S ε : ℤ) : 𝕜) * ((walsh S δ : ℤ) : 𝕜)) • f δ)
  change _ = ((2 ^ Fintype.card ι : 𝕜)⁻¹ * ((walsh S ε : ℤ) : 𝕜) * ((walsh S (ε * δ) : ℤ) : 𝕜)) •
    f (ε * δ)
  have h : ((walsh S δ : ℤ) : 𝕜) = ((walsh S ε : ℤ) : 𝕜) * ((walsh S (ε * δ) : ℤ) : 𝕜) := by
    rw [walsh_mul, ← Int.cast_mul, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [h, mul_assoc]

private lemma convolution_noise (r : 𝕜) :
    convolution 𝕜 ι X (noise (avg 𝕜) r) = noiseOperator 𝕜 ι X r := by
  simp only [noise_eq_sum, map_sum, map_smul, convolution_block, noiseOperator]

/-- Walsh projections are idempotent. -/
theorem walshProjection_idem (S : Finset ι) : IsIdempotentElem (walshProjection 𝕜 X S) := by
  rw [IsIdempotentElem, ← convolution_block, ← map_mul, block_idem avg_idem]

/-- Walsh projections of different sets annihilate each other. -/
theorem walshProjection_mul_of_ne {S T : Finset ι} (h : S ≠ T) :
    walshProjection 𝕜 X S * walshProjection 𝕜 X T = 0 := by
  rw [← convolution_block, ← convolution_block, ← map_mul, block_mul_block_of_ne avg_idem h,
    map_zero]

/-- **Walsh expansion**: the Walsh projections sum to the identity. -/
theorem sum_walshProjection : ∑ S : Finset ι, walshProjection 𝕜 X S = 1 := by
  simp only [← convolution_block, ← map_sum, sum_block, map_one]

/-- The noise operators form a multiplicative family. -/
theorem noiseOperator_mul (r s : 𝕜) :
    noiseOperator 𝕜 ι X r * noiseOperator 𝕜 ι X s = noiseOperator 𝕜 ι X (r * s) := by
  simp only [← convolution_noise, ← map_mul, noise_mul avg_idem]

/-- The noise operator with parameter one is the identity. -/
theorem noiseOperator_one : noiseOperator 𝕜 ι X (1 : 𝕜) = 1 := by
  rw [← convolution_noise, noise_one, map_one]

/-- The noise operator multiplies the Walsh projection of `S` by `r ^ |S|`. -/
theorem noiseOperator_mul_walshProjection (r : 𝕜) (S : Finset ι) :
    noiseOperator 𝕜 ι X r * walshProjection 𝕜 X S = r ^ #S • walshProjection 𝕜 X S := by
  rw [← convolution_noise, ← convolution_block, ← map_mul, noise_mul_block avg_idem, map_smul]

/-- The noise operator multiplies the Walsh function of `S` by `r ^ |S|`. -/
theorem noiseOperator_walshFunction (r : 𝕜) (S : Finset ι) (x : X) :
    noiseOperator 𝕜 ι X r (walshFunction S x) = r ^ #S • walshFunction S x := by
  have h := congrArg (fun T : CubeFun ι X →L[𝕜] CubeFun ι X => T (walshFunction S x))
    (noiseOperator_mul_walshProjection (𝕜 := 𝕜) (X := X) r S)
  change noiseOperator 𝕜 ι X r (walshProjection 𝕜 X S (walshFunction S x))
    = r ^ #S • walshProjection 𝕜 X S (walshFunction S x) at h
  rwa [walshProjection_walshFunction] at h

/-- The noise operator is convolution with the product kernel `∏ i, (1 + r * δ i) / 2`. -/
theorem noiseOperator_apply (r : 𝕜) (f : CubeFun ι X) (ε : SignCube ι) :
    noiseOperator 𝕜 ι X r f ε
      = ∑ δ : SignCube ι, (∏ i, (1 + r * ((δ i : ℤ) : 𝕜)) / 2) • f (ε * δ) := by
  have h : noise (avg 𝕜) r = ∑ δ : SignCube ι,
      MonoidAlgebra.single δ (∏ i, (1 + r * ((δ i : ℤ) : 𝕜)) / 2) := by
    rw [← prod_sum_single fun _ u => (1 + r * ((u : ℤ) : 𝕜)) / 2, noise]
    refine prod_congr rfl fun i _ => ?_
    rw [one_sub_avg, avg, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [MonoidAlgebra.smul_single, ← MonoidAlgebra.single_add]
    congr 1
    rw [smul_eq_mul]; ring
  rw [← convolution_noise, h, convolution_sum_apply]

/-! ### Averaging representation, contractivity and the uniform defect -/

/-- Products of complementary weights sum to one. -/
theorem sum_weights (r : ℝ) : ∑ A : Finset ι, (1 - r) ^ #A * r ^ #Aᶜ = 1 := by
  have h := prod_add (fun _ : ι => 1 - r) (fun _ => r) univ
  simpa [compl_eq_univ_sdiff] using h.symm

/-- **Averaging representation.** The noise operator is the combination of the products of the
commuting coordinate averaging projections over the subsets `A`, with weights
`(1 - r) ^ |A| * r ^ |Aᶜ|`. -/
theorem noiseOperator_eq_average (r : 𝕜) :
    noiseOperator 𝕜 ι X r = ∑ A : Finset ι, ((1 - r) ^ #A * r ^ #Aᶜ) •
      A.noncommProd (coordinateProjection 𝕜 X)
        fun i _ j _ _ => coordinateProjection_commute i j := by
  rw [← convolution_noise, noise_eq_average, map_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [map_smul]
  congr 1
  exact map_prod_eq_noncommProd (convolution 𝕜 ι X : _ →+* (CubeFun ι X →L[𝕜] CubeFun ι X)) A
    (f := avg 𝕜) (g := coordinateProjection 𝕜 X) (fun i => convolution_avg i) _

private lemma norm_convolution_avg_le (i : ι) : ‖convolution 𝕜 ι X (avg 𝕜 i)‖ ≤ 1 := by
  rw [convolution_avg]
  exact norm_coordinateProjection_le i

private lemma norm_convolution_prod_le (A : Finset ι) :
    ‖convolution 𝕜 ι X (∏ i ∈ A, avg 𝕜 i)‖ ≤ 1 := by
  induction A using Finset.induction_on with
  | empty =>
    rw [prod_empty, map_one]
    exact ContinuousLinearMap.norm_id_le
  | insert a s ha ih =>
    rw [prod_insert ha, map_mul]
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_convolution_avg_le a) ih (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))

private lemma noise_eq_real_average (r : ℝ) : noise (avg 𝕜) (r : 𝕜)
    = ∑ A : Finset ι, (((1 - r) ^ #A * r ^ #Aᶜ : ℝ) : 𝕜) • ∏ i ∈ A, avg 𝕜 i := by
  rw [noise_eq_average]
  push_cast
  rfl

/-- For `0 ≤ r ≤ 1` the noise operator is a contraction. -/
theorem norm_noiseOperator_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ‖noiseOperator 𝕜 ι X (r : 𝕜)‖ ≤ 1 := by
  rw [← convolution_noise, noise_eq_real_average, map_sum]
  refine (norm_sum_le_of_le _ fun A _ => ?_).trans (sum_weights (ι := ι) r).le
  have hw : 0 ≤ (1 - r) ^ #A * r ^ #Aᶜ :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _)
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (norm_convolution_prod_le A)

/-- **Uniform defect for noise operators.** If `X` is B-convex with parameters `(k, η)`, `k ≥ 1`,
`η ≥ 0`, then `‖(1 - noiseOperator 𝕜 ι X r) ^ k‖ ≤ 2 ^ k - averageDefect k η / 2` for every
`r ∈ [0, 1]` and every finite index type `ι`. -/
theorem norm_one_sub_noiseOperator_pow_le {k : ℕ} {η : ℝ} (hX : IsBConvexWith X k η) (hk : 0 < k)
    (hη : 0 ≤ η) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ‖(1 - noiseOperator 𝕜 ι X (r : 𝕜)) ^ k‖ ≤ 2 ^ k - averageDefect k η / 2 := by
  have h := norm_map_one_sub_convex_pow_le (convolution 𝕜 ι X) hk
    (hX.piLp 𝕜 hk hη (SignCube ι)) (e := fun A : Finset ι => ∏ i ∈ A, avg 𝕜 i)
    (fun A => by
      rw [IsIdempotentElem, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => avg_idem i)
    norm_convolution_prod_le (c := fun A => (1 - r) ^ #A * r ^ #Aᶜ)
    (fun A => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _)) (sum_weights r)
  rwa [← noise_eq_real_average, map_pow, map_sub, map_one, convolution_noise] at h

/-! ### From a defect to the inverse of `1 + T` -/

/-- Let `T` be an element of a normed algebra over `𝕜` with `‖1‖ ≤ 1`, `‖T‖ ≤ 1` and
`‖(1 - T) ^ k‖ ≤ 2 ^ k - δ`, `δ > 0`. If `E` is a left inverse of `1 + T`, then
`‖E‖ ≤ k * 2 ^ (k - 1) / δ`. -/
theorem norm_inverse_one_add_le {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    (h1 : ‖(1 : A)‖ ≤ 1) {T E : A} (hT : ‖T‖ ≤ 1) (hE : E * (1 + T) = 1)
    {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : ‖(1 - T) ^ k‖ ≤ 2 ^ k - δ) :
    ‖E‖ ≤ k * 2 ^ (k - 1) / δ := by
  have hpow : ∀ (B : A) (c : ℝ), ‖B‖ ≤ c → ∀ n : ℕ, ‖B ^ n‖ ≤ c ^ n := by
    intro B c hB n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hB (norm_nonneg _)
        (pow_nonneg ((norm_nonneg _).trans hB) _))
  have h2 : ‖(2 : A)‖ ≤ 2 := by
    rw [← one_add_one_eq_two]
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : ‖1 - T‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  set Q : A := ∑ i ∈ range k, 2 ^ i * (1 - T) ^ (k - 1 - i) with hQdef
  have hQ : ‖Q‖ ≤ k * 2 ^ (k - 1) := by
    calc ‖Q‖ ≤ ∑ _i ∈ range k, (2 : ℝ) ^ (k - 1) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          refine (norm_mul_le _ _).trans ((mul_le_mul (hpow _ _ h2 i) (hpow _ _ h3 _)
            (norm_nonneg _) (by positivity)).trans_eq ?_)
          rw [← pow_add]
          congr 1
          have := mem_range.1 hi
          omega
      _ = k * 2 ^ (k - 1) := by simp
  have hcomm : Commute (2 : A) (1 - T) := Commute.ofNat_left 2 _
  have hg : (1 + T) * Q = 2 ^ k - (1 - T) ^ k := by
    have h := hcomm.mul_geom_sum₂ k
    rwa [show (2 : A) - (1 - T) = 1 + T by rw [← one_add_one_eq_two]; abel] at h
  have hmain : (2 : 𝕜) ^ k • E = Q + E * (1 - T) ^ k := by
    have h4 : E * 2 ^ k = Q + E * (1 - T) ^ k := by
      have h5 : E * ((1 + T) * Q) = Q := by rw [← mul_assoc, hE, one_mul]
      rw [hg, mul_sub] at h5
      rw [← h5]; abel
    rw [← h4, Algebra.smul_def, map_pow, map_ofNat]
    exact ((Commute.ofNat_left 2 E).pow_left k).eq
  have hn : 2 ^ k * ‖E‖ ≤ k * 2 ^ (k - 1) + ‖E‖ * (2 ^ k - δ) := by
    have h6 : ‖(2 : 𝕜) ^ k • E‖ = 2 ^ k * ‖E‖ := by
      rw [norm_smul, norm_pow, RCLike.norm_ofNat]
    rw [← h6, hmain]
    refine (norm_add_le _ _).trans (add_le_add hQ ((norm_mul_le _ _).trans ?_))
    gcongr
  rw [le_div_iff₀ hδ]
  linarith

/-! ### The semigroup -/

/-- At time zero the semigroup is the identity. -/
theorem walshPoisson_zero : walshPoisson 𝕜 ι X 0 = 1 := by
  simp [walshPoisson, noiseOperator_one]

/-- The semigroup law, valid for all real times. -/
theorem walshPoisson_add (s t : ℝ) :
    walshPoisson 𝕜 ι X (s + t) = walshPoisson 𝕜 ι X s * walshPoisson 𝕜 ι X t := by
  rw [walshPoisson, walshPoisson, walshPoisson, noiseOperator_mul, neg_add, Real.exp_add]
  push_cast
  rfl

/-- The semigroup multiplies the Walsh function of `S` by `exp (-t |S|)`. -/
theorem walshPoisson_walshFunction (t : ℝ) (S : Finset ι) (x : X) :
    walshPoisson 𝕜 ι X t (walshFunction S x)
      = (Real.exp (-t * #S) : 𝕜) • walshFunction S x := by
  rw [walshPoisson, noiseOperator_walshFunction, mul_comm, Real.exp_nat_mul]
  push_cast
  rfl

/-- The semigroup as convolution with the product kernel `∏ i, (1 + exp (-t) * δ i) / 2`. -/
theorem walshPoisson_apply (t : ℝ) (f : CubeFun ι X) (ε : SignCube ι) :
    walshPoisson 𝕜 ι X t f ε = ∑ δ : SignCube ι,
      (∏ i, (1 + (Real.exp (-t) : 𝕜) * ((δ i : ℤ) : 𝕜)) / 2) • f (ε * δ) :=
  noiseOperator_apply _ f ε

/-- The semigroup as a combination of products of commuting coordinate averaging projections. For
`t ≥ 0` the weights are nonnegative, and they sum to one by `sum_weights`. -/
theorem walshPoisson_eq_average (t : ℝ) :
    walshPoisson 𝕜 ι X t = ∑ A : Finset ι,
      (((1 - Real.exp (-t)) ^ #A * Real.exp (-t) ^ #Aᶜ : ℝ) : 𝕜) •
        A.noncommProd (coordinateProjection 𝕜 X)
          fun i _ j _ _ => coordinateProjection_commute i j := by
  rw [walshPoisson, noiseOperator_eq_average]
  push_cast
  rfl

/-- The semigroup is contractive for nonnegative times. -/
theorem norm_walshPoisson_le {t : ℝ} (ht : 0 ≤ t) : ‖walshPoisson 𝕜 ι X t‖ ≤ 1 :=
  norm_noiseOperator_le (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))

/-- **Uniform defect.** If `X` is B-convex with parameters `(k, η)`, `k ≥ 1`, `η ≥ 0`, then
`‖(1 - walshPoisson 𝕜 ι X t) ^ k‖ ≤ 2 ^ k - averageDefect k η / 2` for all `t ≥ 0` and all finite
index types `ι`; the bound does not depend on the number of coordinates. -/
theorem norm_one_sub_walshPoisson_pow_le {k : ℕ} {η : ℝ} (hX : IsBConvexWith X k η) (hk : 0 < k)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - walshPoisson 𝕜 ι X t) ^ k‖ ≤ 2 ^ k - averageDefect k η / 2 :=
  norm_one_sub_noiseOperator_pow_le hX hk hη (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith))

/-- For every real `t` the operator `1 + walshPoisson 𝕜 ι X t` is invertible, and its inverse is
the Walsh multiplier with symbol `(1 + exp (-t) ^ |S|)⁻¹`. No assumption on `X` is needed. -/
theorem one_add_walshPoisson_inverse (t : ℝ) :
    IsUnit (1 + walshPoisson 𝕜 ι X t) ∧ Ring.inverse (1 + walshPoisson 𝕜 ι X t)
      = ∑ S : Finset ι, (1 + (Real.exp (-t) : 𝕜) ^ #S)⁻¹ • walshProjection 𝕜 X S := by
  have hr : ∀ n : ℕ, 1 + (Real.exp (-t) : 𝕜) ^ n ≠ 0 := fun n => by
    have : (0 : ℝ) < 1 + Real.exp (-t) ^ n := by positivity
    exact_mod_cast this.ne'
  have h := noise_resolvent (avg_idem (𝕜 := 𝕜) (ι := ι)) hr
  have h' := (mul_comm _ _).trans h
  have e1 := congrArg (convolution 𝕜 ι X) h
  have e2 := congrArg (convolution 𝕜 ι X) h'
  simp only [map_mul, map_add, map_one, convolution_noise, map_sum, map_smul,
    convolution_block] at e1 e2
  let u : (CubeFun ι X →L[𝕜] CubeFun ι X)ˣ := ⟨1 + walshPoisson 𝕜 ι X t, _, e1, e2⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

/-- **Uniform bound for `(1 + P_t)⁻¹`.** If `X` is B-convex with parameters `(k, η)`, `k ≥ 1`,
`η > 0`, then for all `t ≥ 0` and all finite index types `ι` the inverse of
`1 + walshPoisson 𝕜 ι X t` has norm at most `k * 2 ^ k / averageDefect k η`. -/
theorem norm_inverse_one_add_walshPoisson_le {k : ℕ} {η : ℝ} (hX : IsBConvexWith X k η)
    (hk : 0 < k) (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    ‖Ring.inverse (1 + walshPoisson 𝕜 ι X t)‖ ≤ k * 2 ^ k / averageDefect k η := by
  have hu := (one_add_walshPoisson_inverse (𝕜 := 𝕜) (ι := ι) (X := X) t).1
  have hβ := averageDefect_pos hk hη
  have h := norm_inverse_one_add_le (𝕜 := 𝕜) ContinuousLinearMap.norm_id_le
    (norm_walshPoisson_le (𝕜 := 𝕜) (ι := ι) (X := X) ht)
    (Ring.inverse_mul_cancel _ hu) (half_pos hβ) (norm_one_sub_walshPoisson_pow_le hX hk hη.le ht)
  refine h.trans_eq ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
  field_simp

end CosineNormGapAndPisier.WalshPoissonSemigroup
