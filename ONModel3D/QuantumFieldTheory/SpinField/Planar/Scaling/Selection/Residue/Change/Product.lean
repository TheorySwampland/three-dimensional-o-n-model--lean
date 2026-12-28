module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Close

/-! Compatibility of the centered formal substitution with an
operator acting on a vector. Testing every straight line gives the
exact Cauchy product on homogeneous diagonals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Finset Meet Residue Residue.Restriction FormalMultilinearSeries
open scoped Topology

variable {ι X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private noncomputable def line (v : FormalMultilinearSeries ℝ X E) (x : X) :
    FormalMultilinearSeries ℝ ℝ E :=
  v.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

private theorem line_coeff (p : FormalMultilinearSeries ℝ E F)
    (v : FormalMultilinearSeries ℝ X E) (x : X) (n : ℕ) :
    (p.comp (line v x)).coeff n = (p.comp v) n (fun _ => x) := by
  simp only [coeff, FormalMultilinearSeries.comp, sum_apply, compAlongComposition_apply]
  refine sum_congr rfl fun c _ => ?_
  apply congrArg
  funext j
  rw [applyComposition, applyComposition, line, compContinuousLinearMap_apply]
  apply congrArg
  funext k
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight x) 1 = x
  simp

theorem apply_comp (A : Family ι E (F →L[ℝ] G)) (f : Family ι E F) {v : Family ι X E}
    (hv : ∀ s, v s 0 = 0) (s : ι) (n : ℕ) (x : X) :
    ((apply A f s).comp (v s)) n (fun _ => x) =
      apply (fun t => (A t).comp (v t)) (fun t => (f t).comp (v t)) s n (fun _ => x) := by
  have hp : Factor (pure ()) (fun _ => 0) (fun _ => apply A f s) (fun _ => f s)
      (fun _ => A s) := by
    refine ⟨bounded_fixed _, fun i N => ⟨1, zero_lt_one, Eventually.of_forall fun _ y => ?_⟩⟩
    simp only [apply_diag, productTerm, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg le_rfl _)) (pow_nonneg (norm_nonneg _) _)
  have h₀ : line (v s) x 0 = 0 := by
    ext
    simp only [line, compContinuousLinearMap_apply, hv, _root_.zero_apply]
  have he := pull_factor hp tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (bounded_fixed (line (v s) x)) (fun _ => h₀) (bounded_fixed _) (bounded_fixed _) n
  have he' : ((apply A f s).comp (line (v s) x)).coeff n =
      coeffApply ((A s).comp (line (v s) x)).coeff ((f s).comp (line (v s) x)).coeff n :=
    sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)
  rw [apply_diag]
  simpa only [coeffApply, line_coeff, productTerm] using he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
