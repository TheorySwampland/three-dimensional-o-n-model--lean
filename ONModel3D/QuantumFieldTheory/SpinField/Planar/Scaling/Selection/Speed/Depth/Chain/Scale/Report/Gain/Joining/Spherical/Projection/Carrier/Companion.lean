module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Adjust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The adjustment is chosen by the same finite-dimensional
inverse for all cells. Its action on the injected low coordinates
does not depend on how that inverse was extended. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable (q : E →L[ℝ] U) (j : U →L[ℝ] E)

theorem companion [CompleteSpace U] (h : ‖1-q.comp j‖ ≤ 1/2) :
    ∃ v : E →L[ℝ] U, (∀ y, v (j y) = y) ∧ ‖v‖ ≤ 2*‖q‖ := by
  obtain ⟨w,hw,hc⟩ := Reference.Boundary.correction q j h
  refine ⟨w.comp q,?_,(w.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
  intro y
  have hi := (1-q.comp j).le_of_opNorm_le h (w (q (j y))-y)
  change ‖w (q (j y))-y-q (j (w (q (j y))-y))‖ ≤ _ at hi
  rw [map_sub,map_sub,hw,sub_self,sub_zero] at hi
  change w (q (j y)) = y
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hi,norm_nonneg (w (q (j y))-y)]))

variable {ι : Type*} (Y : ι → U →L[ℝ] G)

theorem fit [CompleteSpace U] (h : ‖1-q.comp j‖ ≤ 1/2) (hy : ∀ i, ‖Y i‖ ≤ C) :
    ∃ A : ι → E →L[ℝ] G, ∀ i, ‖A i‖ ≤ C*(2*‖q‖) ∧
      ∀ y, adapted (A i) (pure (j y)) = ((j y,Y i y),0) := by
  obtain ⟨v,hv,hc⟩ := companion q j h
  refine ⟨fun i => (Y i).comp v,fun i => ⟨((Y i).opNorm_comp_le v).trans
    (mul_le_mul (hy i) hc (norm_nonneg v) ((norm_nonneg _).trans (hy i))),?_⟩⟩
  intro y
  change ((j y,0+Y i (v (j y))),(0:G)) = _
  rw [hv,zero_add]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
