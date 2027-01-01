module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Section
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the change of low representative to the kernel.
The inverse of the retained motion is paid only after this loss
has acquired the high decay factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable {J W : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : E →L[ℝ] U} {S : U →L[ℝ] E} {L : U →L[ℝ] U} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r R : ℝ}
    {a : Projection.Section E V} {b : Projection.Section U J}

def incident (a : Projection.Section E V) (b : Projection.Section U J)
    (S : U →L[ℝ] E) (K : ℝ) := K*(‖b.push‖ + ‖a.loss b S‖)

theorem Tracks.representative (w : Tracks P S L T D K r)
    (hf : a.Fits b P) (h : ∀ x, P (S x) = x) (hr : 0 ≤ r)
    (A : J ≃L[ℝ] J) (hA : ∀ y, L (b.push y) = b.push (A y))
    (hi : r*‖A.symm.toContinuousLinearMap‖ ≤ 1) (y : J) :
    ‖D (pure (a.push (a.insert b S y)))‖ ≤ incident a b S K*‖A y‖ := by
  have hk := w.nonneg
  have hz := w.high (pure (a.loss b S y)) (hf.loss_zero h y)
  rw [pure_norm] at hz
  have hy : r*‖y‖ ≤ ‖A y‖ := by
    have he := A.symm.toContinuousLinearMap.le_opNorm (A y)
    change ‖A.symm (A y)‖ ≤ _ at he
    rw [A.symm_apply_apply] at he
    refine (mul_le_mul_of_nonneg_left he hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  have hh := hz.trans (mul_le_mul_of_nonneg_left ((a.loss b S).le_opNorm y) (by positivity))
  have hl := w.low (b.push y)
  rw [hA] at hl
  have hc := hl.trans (mul_le_mul_of_nonneg_left (b.push.le_opNorm (A y)) hk)
  change ‖D (pure (a.push (a.insert b S y) - S (b.push y)))‖ ≤ _ at hh
  rw [map_sub,map_sub] at hh
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hh hc).trans ?_)
  unfold incident
  linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ K*‖a.loss b S‖ by positivity)]

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
