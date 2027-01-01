module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Eliminate

/-! At every pass through the reference spectrum the defect moves
one layer deeper into the nilpotent filtration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {A B S D : X →L[ℝ] X}

theorem remove_commutes (h : A*S = S*A) (l : List ℝ) (x : X) :
    remove A l (S x) = S (remove A l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    have he : A (S x) = S (A x) := congrArg (fun L : X →L[ℝ] X => L x) h
    rw [remove_cons,remove_cons,he,← map_smul,← map_sub,ih]

theorem remove_raise (h : A*S = S*A) (hd : A = B + S*D)
    (l : List ℝ) (x y : X) :
    ∃ z, remove A l (x + S y) = remove B l x + S z := by
  induction l generalizing x y with
  | nil => exact ⟨y,rfl⟩
  | cons c l ih =>
    have he : A (S y) = S (A y) := congrArg (fun L : X →L[ℝ] X => L y) h
    have hx : A x = B x + S (D x) := congrArg (fun L : X →L[ℝ] X => L x) hd
    have hu : A (x + S y) - c • (x + S y) =
        B x - c • x + S (D x + A y - c • y) := by
      rw [map_add,hx,he,smul_add,map_sub,map_add,map_smul]
      abel
    rw [remove_cons,remove_cons,hu]
    exact ih _ _

theorem remove_range (h : A*S = S*A) (hd : A = B + S*D) {l : List ℝ}
    (hl : remove B l = 0) (x : X) : ∃ y, remove A l x = S y := by
  obtain ⟨y,hy⟩ := remove_raise h hd l x 0
  exact ⟨y,by simpa only [map_zero,add_zero,hl,_root_.zero_apply,zero_add] using! hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
