module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Settled
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Input

/-! The difference of a double label and its smoothed square as the traceless part of one
bilinear reading. Its value on two orthogonal directions does not depend on them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window)
open Ratio.Far (seed seed_nonneg seed_support)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.Critical (rotate IsSpinSymmetric)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The bilinear kernel of the difference, for the unit `u` of the second charge. -/
def gapKernel (a w : ℕ) (u : ℝ) (y y' : Site) : ℝ :=
  (if y = y' then seed (2 ^ a) y / u else 0) -
    ∑ x ∈ box (2 ^ a), seed (2 ^ a) x * (leaf a w x y * leaf a w x y')

theorem gapKernel_symm (a w : ℕ) (u : ℝ) (y y' : Site) : gapKernel a w u y y' = gapKernel a w u y' y := by
  have h : (if y = y' then seed (2 ^ a) y / u else 0) = if y' = y then seed (2 ^ a) y' / u else 0 := by
    by_cases h : y = y'
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [gapKernel, gapKernel, h]
  simp only [mul_comm (leaf a w _ y)]

/-- The reading of a smoothed label along one direction. -/
def along (a w : ℕ) (x : Site) (e : SpinSpace N) (σ : SpinConfiguration N) : ℝ :=
  ∑ y ∈ box (2 ^ (a + 1)), leaf a w x y * ⟪e, (σ y).val⟫_ℝ

theorem quad_gap (a w : ℕ) (u : ℝ) (e f : SpinSpace N) (σ : SpinConfiguration N) :
    quad (box (2 ^ (a + 1))) (gapKernel a w u) e f σ = ∑ x ∈ box (2 ^ a), seed (2 ^ a) x *
      (⟪e, (σ x).val⟫_ℝ * ⟪f, (σ x).val⟫_ℝ / u - along a w x e σ * along a w x f σ) := by
  have hsub : box (2 ^ a) ⊆ box (2 ^ (a + 1)) :=
    Ratio.box_mono (Nat.pow_le_pow_right two_pos (Nat.le_succ a))
  have h1 : ∑ y ∈ box (2 ^ (a + 1)), ∑ y' ∈ box (2 ^ (a + 1)),
      (if y = y' then seed (2 ^ a) y / u else 0) * (⟪e, (σ y).val⟫_ℝ * ⟪f, (σ y').val⟫_ℝ) =
        ∑ x ∈ box (2 ^ a), seed (2 ^ a) x * (⟪e, (σ x).val⟫_ℝ * ⟪f, (σ x).val⟫_ℝ / u) := by
    rw [sum_subset hsub fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp fun h => hx (seed_support _ h), zero_mul]]
    refine sum_congr rfl fun y hy => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left hy]
    ring
  have h2 : ∑ y ∈ box (2 ^ (a + 1)), ∑ y' ∈ box (2 ^ (a + 1)),
      (∑ x ∈ box (2 ^ a), seed (2 ^ a) x * (leaf a w x y * leaf a w x y')) *
        (⟪e, (σ y).val⟫_ℝ * ⟪f, (σ y').val⟫_ℝ) =
      ∑ x ∈ box (2 ^ a), seed (2 ^ a) x * (along a w x e σ * along a w x f σ) := by
    simp only [sum_mul]
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [along, along, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y' _ => by ring
  simp only [quad, gapKernel, sub_mul, sum_sub_distrib, mul_sub]
  rw [h1, h2]

theorem window_along {a w : ℕ} {x : Site} (hx : x ∈ box (2 ^ a)) (σ : SpinConfiguration N) :
    window i j (leaf a w x) σ = (along a w x (EuclideanSpace.single i 1) σ : ℂ) +
      Complex.I * (along a w x (EuclideanSpace.single j 1) σ : ℂ) := by
  rw [window, Finsupp.sum_of_support_subset _ (leaf_source hx).support _ (by simp), along, along]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [coord, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

/-- The complex difference of the module `Selector`. -/
def gap2 (i j : Fin N) (a w : ℕ) (u : ℝ) (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ box (2 ^ a), (seed (2 ^ a) x : ℂ) *
    (coord i j (σ x) ^ 2 / (u : ℂ) - window i j (leaf a w x) σ ^ 2)

theorem gap_parts (a w : ℕ) (u : ℝ) (σ : SpinConfiguration N) :
    (gap2 i j a w u σ).re = quad (box (2 ^ (a + 1))) (gapKernel a w u) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) σ - quad (box (2 ^ (a + 1))) (gapKernel a w u)
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) σ ∧
      (gap2 i j a w u σ).im = 2 * quad (box (2 ^ (a + 1))) (gapKernel a w u)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) σ := by
  have key (x : Site) (hx : x ∈ box (2 ^ a)) : (seed (2 ^ a) x : ℂ) *
      (coord i j (σ x) ^ 2 / (u : ℂ) - window i j (leaf a w x) σ ^ 2) =
      ((seed (2 ^ a) x * (((σ x).val i * (σ x).val i / u -
          along a w x (EuclideanSpace.single i 1) σ * along a w x (EuclideanSpace.single i 1) σ) -
        ((σ x).val j * (σ x).val j / u -
          along a w x (EuclideanSpace.single j 1) σ * along a w x (EuclideanSpace.single j 1) σ)) : ℝ) : ℂ) +
      ((2 * (seed (2 ^ a) x * ((σ x).val i * (σ x).val j / u -
          along a w x (EuclideanSpace.single i 1) σ * along a w x (EuclideanSpace.single j 1) σ)) : ℝ) : ℂ) *
        Complex.I := by
    rw [window_along hx, coord]
    push_cast
    linear_combination ((seed (2 ^ a) x : ℂ) * (((σ x).val j : ℂ) ^ 2 / u -
      (along a w x (EuclideanSpace.single j 1) σ : ℂ) ^ 2)) * Complex.I_sq
  have h1 : gap2 i j a w u σ = ((quad (box (2 ^ (a + 1))) (gapKernel a w u) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) σ - quad (box (2 ^ (a + 1))) (gapKernel a w u)
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) σ : ℝ) : ℂ) +
      ((2 * quad (box (2 ^ (a + 1))) (gapKernel a w u)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) σ : ℝ) : ℂ) * Complex.I := by
    rw [gap2, sum_congr rfl key, sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
      quad_gap, quad_gap, quad_gap, ← sum_sub_distrib, mul_sum]
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, mul_sub]
  rw [h1]
  constructor <;> simp

/-- Two orthonormal pairs differ by an isometry. -/
theorem exists_isometry {e f u v : SpinSpace N} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U e = u ∧ U f = v := by
  let R := (ℝ ∙ (e - u))ᗮ.reflection
  have h1 : R e = u := Submodule.reflection_sub (he.trans hu.symm)
  let S := (ℝ ∙ (R f - v))ᗮ.reflection
  have h2 : S (R f) = v := Submodule.reflection_sub (by rw [LinearIsometryEquiv.norm_map, hf, hv])
  have h3 : S u = u := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, real_inner_comm,
      real_inner_comm u v, huv, sub_zero, ← h1, LinearIsometryEquiv.inner_map_map, hef]
  exact ⟨R.trans S, by simp [h1, h3], by simp [h2]⟩

theorem continuous_quad (B : Finset Site) (c : Site → Site → ℝ) (u v : SpinSpace N) :
    Continuous (quad B c u v) := by
  unfold quad
  have h (w : SpinSpace N) (x : Site) : Continuous fun σ : SpinConfiguration N => ⟪w, (σ x).val⟫_ℝ :=
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul ((h u x).mul (h v y))

theorem quad_rotate (hs : IsSpinSymmetric ν) (B : Finset Site) (c : Site → Site → ℝ)
    {e f u v : SpinSpace N} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ∫ σ, quad B c u v σ ^ 2 ∂ν.toMeasure = ∫ σ, quad B c e f σ ^ 2 ∂ν.toMeasure := by
  obtain ⟨U, h1, h2⟩ := exists_isometry hu hv huv he hf hef
  have h3 (σ : SpinConfiguration N) : quad B c e f (rotate U σ) = quad B c u v σ := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h4 (z : Site) : (rotate U σ z).val = U (σ z).val := rfl
    rw [h4, h4, ← h1, ← h2, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  have h5 := Growth.integral_preserving (hs U) (F := fun σ => quad B c e f σ ^ 2)
    ((continuous_quad B c e f).pow 2)
  simp only [h3] at h5
  exact h5

/-- The bilinear reading along two orthogonal directions is small with the difference. -/
theorem gap_square (hs : IsSpinSymmetric ν) (hij : i ≠ j) (a w : ℕ) (r : ℝ) {u v : SpinSpace N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    4 * ∫ σ, quad (box (2 ^ (a + 1))) (gapKernel a w r) u v σ ^ 2 ∂ν.toMeasure ≤
      ∫ σ, ‖gap2 i j a w r σ‖ ^ 2 ∂ν.toMeasure := by
  rw [quad_rotate hs _ _ (e := EuclideanSpace.single i 1) (f := EuclideanSpace.single j 1)
    (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left, hij]) hu hv huv,
    ← integral_const_mul]
  have cg : Continuous (gap2 (N := N) i j a w r) := by
    unfold gap2
    exact continuous_finsetSum _ fun x _ => continuous_const.mul
      ((((Growth.continuous_site i j x).pow 2).div_const _).sub
        ((Duration.continuous_window i j _).pow 2))
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine integral_mono (hi (continuous_const.mul ((continuous_quad _ _ _ _).pow 2)))
    (hi (cg.norm.pow 2)) fun σ => ?_
  have h1 := (gap_parts (i := i) (j := j) a w r σ).2
  have h2 := Complex.abs_im_le_norm (gap2 i j a w r σ)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs, h1] at h3
  dsimp only
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
