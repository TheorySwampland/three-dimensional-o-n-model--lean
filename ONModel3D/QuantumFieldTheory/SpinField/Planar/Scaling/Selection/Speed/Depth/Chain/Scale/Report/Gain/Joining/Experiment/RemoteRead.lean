module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ShrinkTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FitTurn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Repriced

/-! The rotation need only be checked against remote words before the final open-slot insertion. Transport that statement through contraction and the actual change of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Local Mass Room point scale)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Letter.Period.Magnetic.Initial.Window (shrink shrink_tested shrink_point reduced)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (push push_point turn item probe Same Cover)
open Selection.Network.Flow.Mark.Orbit (polarity)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η θ : Wide} {o : F.Tables}
    (h : Room F u η γ) (n : ℕ) (g : Group3)

open Selection.Letter.Period.Magnetic.Recovery (reprice)
variable {h} {x y : Mass F u} {Y Z : Fin 2 → Mass F u}

theorem Equivalent.turn (hp : Cube.Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hx : Equivalent h o x y) : Equivalent h o (push g x) (push g y) := by
  intro O ho
  have hh := Cube.remote g⁻¹ ho
  have hx' := Cube.probe_push h o hp g (Cube.Cover.of_remote hh h.upper) x
  have hy' := Cube.probe_push h o hp g (Cube.Cover.of_remote hh h.upper) y
  rw [Cube.family_cancel,hx _ hh] at hx'
  rw [Cube.family_cancel] at hy'
  exact mul_left_cancel₀ (abs_pos.mp (by rw [Mark.Orbit.abs_polarity]; exact one_pos))
    (hx'.symm.trans hy')

theorem ColorRead.exchange (hp : Cube.Preserves F (Flow.value F.cost F.period_pos o η.width))
    (hy : ColorRead h o Y) (he : ∀ i, Equivalent h o (Z i) (Y i)) :
    ColorRead h o Z := by
  intro k i O ho
  rw [(he i).turn k hp _ ho,hy k i O ho,map_smul,map_smul,he _ O ho]

theorem ColorRead.scale (hy : ColorRead h o Y) (r : ℝ) :
    ColorRead h o (fun i => r • Y i) := by
  intro k i O ho
  rw [map_smul,smul_comm (k.2.sign i),map_smul,map_smul,hy k i _ ho]

theorem ColorRead.contract (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hy : ColorRead h o Y) : ColorRead h o (fun i => shrink h n (Y i)) := by
  intro k i O ho
  rw [push_shrink,← map_smul]
  change Calibration.Gap.Fan.outer h o n O (push k (Y i)) =
    Calibration.Gap.Fan.outer h o n O (k.2.sign i • Y (k.2.perm i))
  rw [Cube.delay h o n ho hi]
  exact hy k i _ (Cube.far n ho)

theorem ColorRead.reprice {q : Room F u θ γ} (hw : η.val ≤ θ.val)
    (hs : Flow.value F.cost F.period_pos o η.width = Flow.value F.cost F.period_pos o θ.width)
    (hy : ColorRead q o Y) : ColorRead h o (reprice (le_refl u) hw ∘ Y) := by
  intro k i O ho
  simp only [Function.comp_apply,pushed_reprice,← map_smul
    (Selection.Letter.Period.Magnetic.Recovery.reprice (F := F) (le_refl u) hw)]
  rw [repriced h q hw hs,repriced h q hw hs]
  exact hy k i O ho

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
