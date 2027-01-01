module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Repeat

/-! Lifting the reference polynomial to the constant operator on
the arc coefficients does not change any of its roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem remove_diagonal (n : ℕ) (B : X →L[ℝ] X) (l : List ℝ)
    (x : Values n X) (i : Index n) :
    remove (Power.diagonal n B) l x i = remove B l (x i) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    rw [remove_cons,remove_cons,ih]
    rfl

theorem remove_jet {n : ℕ} {A : Values n (X →L[ℝ] X)} {B : X →L[ℝ] X}
    (hA : Power.Base A B) {l : List ℝ} (hl : remove B l = 0) :
    remove (Letter.Period.Magnetic.Recovery.apply A) (rounds l (n+1)) = 0 := by
  obtain ⟨D,hD⟩ := Power.divide hA
  refine remove_nilpotent (B := Power.diagonal n B)
    (D := Letter.Period.Magnetic.Recovery.apply D) ?_ ?_ ?_ (Power.shift_nil n)
  · exact ContinuousLinearMap.ext (fun x => (Power.commute A _ x).symm)
  · rw [hD,Power.apply_add,Power.apply_pure]
    exact congrArg (Power.diagonal n B + ·) (ContinuousLinearMap.ext (Power.left D _))
  · ext1 x
    funext i
    rw [remove_diagonal,hl]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
