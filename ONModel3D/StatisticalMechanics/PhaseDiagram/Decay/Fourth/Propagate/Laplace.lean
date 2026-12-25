module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Cell

/-! The Laplacian in coordinates: sums, products, affine changes of the variable, and the
second derivatives of the restrictions to small cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Finset
open scoped ContDiff Laplacian

variable {f g : Space → ℝ}

/-- The coordinate vectors. -/
def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- A partial derivative. -/
def slope (f : Space → ℝ) (i : Fin 3) (x : Space) : ℝ := fderiv ℝ f x (axis i)

theorem slope_smooth (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (slope f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem laplace_eq (hf : ContDiff ℝ ∞ f) (x : Space) :
    (Δ f) x = ∑ i, slope (slope f i) i x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  refine sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [iteratedFDeriv_two_apply]
  unfold slope axis
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem slope_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    slope (fun y => f y * g y) i = fun x => f x * slope g i x + g x * slope f i x := by
  funext x
  unfold slope
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp

theorem slope_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Space) :
    slope (fun y => f y + g y) i x = slope f i x + slope g i x := by
  unfold slope
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp

theorem laplace_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space) :
    (Δ fun y => f y * g y) x =
      f x * (Δ g) x + 2 * ∑ i, slope f i x * slope g i x + g x * (Δ f) x := by
  rw [laplace_eq (hf.mul hg),laplace_eq hf,laplace_eq hg,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [slope_mul hf hg i,slope_add (hf.mul (slope_smooth hg i)) (hg.mul (slope_smooth hf i)),
    slope_mul hf (slope_smooth hg i),slope_mul hg (slope_smooth hf i)]
  ring

theorem slope_affine (hf : ContDiff ℝ ∞ f) (s : ℝ) (a : Space) (i : Fin 3) :
    slope (fun y => f (s • y - a)) i = fun x => s * slope f i (s • x - a) := by
  funext x
  unfold slope
  have h1 : HasFDerivAt (fun y : Space => s • y - a) (s • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).const_smul s).sub_const a
  have h2 := (hf.differentiable (by simp) (s • x - a)).hasFDerivAt.comp x h1
  change fderiv ℝ (f ∘ fun y => s • y - a) x (axis i) = _
  rw [h2.fderiv]
  simp

theorem laplace_affine (hf : ContDiff ℝ ∞ f) (s : ℝ) (a x : Space) :
    (Δ fun y => f (s • y - a)) x = s^2 * (Δ f) (s • x - a) := by
  have hc : ContDiff ℝ ∞ fun y : Space => s • y - a := (contDiff_const_smul s).sub contDiff_const
  rw [laplace_eq (f := fun y => f (s • y - a)) (hf.comp hc),laplace_eq hf,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h2 : slope (fun y => s * slope f i (s • y - a)) i x =
      s * slope (fun y => slope f i (s • y - a)) i x := by
    have hd : DifferentiableAt ℝ (fun y => slope f i (s • y - a)) x :=
      ((slope_smooth hf i).comp hc).differentiable (by simp) x
    change fderiv ℝ (fun y => s * slope f i (s • y - a)) x (axis i) = s * fderiv ℝ _ x (axis i)
    rw [fderiv_const_mul hd]
    simp
  rw [slope_affine hf,h2,slope_affine (slope_smooth hf i)]
  ring

theorem laplace_sum {ι : Type*} (I : Finset ι) {F : ι → Space → ℝ}
    (hF : ∀ i ∈ I, ContDiff ℝ ∞ (F i)) : Δ (∑ i ∈ I, F i) = ∑ i ∈ I, Δ (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => funext x; rw [sum_empty,sum_empty]; exact laplacian_support (f := 0) (by simp)
  | insert i I hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ I, F j) := by
      have := ContDiff.sum (s := I) (f := F) fun j hj => hF j (mem_insert_of_mem hj)
      convert this using 1; funext x; exact Finset.sum_apply _ _ _
    rw [sum_insert hi,sum_insert hi,← ih fun j hj => hF j (mem_insert_of_mem hj)]
    funext x
    exact ContDiffAt.laplacian_add ((hF i (mem_insert_self _ _)).contDiffAt.of_le (by simp))
      (hs.contDiffAt.of_le (by simp))

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Smooth.slope
    (hf : Smooth f) (i : Fin 3) : Smooth (slope f i) :=
  ⟨slope_smooth hf.smooth i,hf.compact.fderiv_apply (𝕜 := ℝ) (axis i)⟩

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Smooth.exists_bound
    (hf : Smooth f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => by simpa using hC x⟩

/-- The Laplacian of the restriction to a cell of size `s` is of order `s⁻²`. -/
theorem laplace_cell (hf : Smooth f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ a x : Space,
    |(Δ fun y => f y * cell s a y) x| ≤ C * (s⁻¹)^2 := by
  obtain ⟨A,pA,hA⟩ := hf.exists_bound
  obtain ⟨B,pB,hB⟩ := hf.laplacian.exists_bound
  obtain ⟨A',pA',hA'⟩ := unit_smooth.exists_bound
  obtain ⟨B',pB',hB'⟩ := unit_smooth.laplacian.exists_bound
  choose D pD hD using fun i => (hf.slope i).exists_bound
  choose D' pD' hD' using fun i => (unit_smooth.slope i).exists_bound
  have pS : 0 ≤ ∑ i, D i * D' i := sum_nonneg fun i _ => mul_nonneg (pD i) (pD' i)
  refine ⟨A*B' + 2 * ∑ i, D i * D' i + A' * B,by positivity,fun s hs h1 a x => ?_⟩
  have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr h1
  have hi2 : 1 ≤ (s⁻¹)^2 := one_le_pow₀ hi
  have hi1 : s⁻¹ ≤ (s⁻¹)^2 := by nlinarith
  rw [laplace_mul hf.smooth (cell_smooth s a)]
  have h1 : |f x * (Δ (cell s a)) x| ≤ A * (B' * (s⁻¹)^2) := by
    unfold cell
    rw [laplace_affine unit_smooth.smooth,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s⁻¹),mul_comm B']
    exact mul_le_mul (hA x) (mul_le_mul_of_nonneg_left (hB' _) (sq_nonneg _)) (by positivity) pA
  have h2 : |cell s a x * (Δ f) x| ≤ A' * (B * (s⁻¹)^2) := by
    rw [abs_mul]
    exact mul_le_mul (hA' _) ((hB x).trans (le_mul_of_one_le_right pB hi2)) (abs_nonneg _) pA'
  have h3 : |∑ i, slope f i x * slope (cell s a) i x| ≤ ∑ i, D i * (D' i * (s⁻¹)^2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    unfold cell
    rw [slope_affine unit_smooth.smooth,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hs),mul_comm (D' i)]
    exact mul_le_mul (hD i x) (mul_le_mul hi1 (hD' i _) (abs_nonneg _) (sq_nonneg _))
      (by positivity) (pD i)
  have h4 : ∑ i, D i * (D' i * (s⁻¹)^2) = (∑ i, D i * D' i) * (s⁻¹)^2 := by
    rw [sum_mul]; exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [h4] at h3
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul 2,abs_two]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
