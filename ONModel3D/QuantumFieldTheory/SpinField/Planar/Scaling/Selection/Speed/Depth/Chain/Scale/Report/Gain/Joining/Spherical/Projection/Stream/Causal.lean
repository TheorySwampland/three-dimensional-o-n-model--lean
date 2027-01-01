module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Feed

/-! The inverse Laurent denominator solves the finite renewal when
the component on the nonpositive half-line vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℕ → E →L[ℝ] E) (F : V →L[ℝ] E) (D : V →L[ℝ] V) (r : E →L[ℝ] V)

variable {A} {T : Line E →L[ℝ] Line E} {Z : Line V →L[ℝ] Line V}
    {C : V →L[ℝ] V} (ht : Causal T A) (hD : ∀ y, D (C y) = y)
    (hZ : Z = Line.move 0 C - (Line.move 0 r).comp (T.comp (Line.move 0 F)))

include ht hD hZ in
theorem causal (n : ℕ) (x : E) (b w : Line V)
    (he : Z w = b + Line.move 0 r (T (Line.atom x))) (hw : ∀ j ≤ (0:ℤ), w j = 0) :
    renewal A F D r n x + feed A F D r n b = whole T F x w n := by
  refine forward F D r ht x b w hw n ?_
  intro j hj _
  have hz := congrArg (fun u : Line V => u (j:ℤ)) he
  change Z w (j:ℤ) = b j + r (T (Line.atom x) ((j:ℤ)-0)) at hz
  rw [hZ,_root_.sub_apply,_root_.sub_apply,Line.move_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,Line.move_apply,sub_zero] at hz
  have hu : C (w j) = b j + r (whole T F x w j) := by
    change C (w j) = b j + r (Line.atom x j + T (Line.atom x) j + T (Line.move 0 F w) j)
    rw [Line.atom_apply,ite_eq_right (by omega),zero_add,map_add,← add_assoc]
    exact eq_add_of_sub_eq hz
  exact (hD _).symm.trans (congrArg D hu)

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
