module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Clearance
import Mathlib.MeasureTheory.Group.LIntegral

/-! Measure the entire transported shell before applying its mass cutoff, including the empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow MeasureTheory
open QFTInfra.Foundation (Point)
open Calibration.Symmetry
open Mark.Tree (nodes)
open scoped Classical ENNReal

theorem move_mass (R : Rigid) (f : Point 2 → ℝ≥0∞) :
    (∫⁻ z, f (R.point z)) = ∫⁻ z, f z := by
  have ht (g : Point 2 → ℝ≥0∞) :
      (∫⁻ y : Network.Volume.Space, g (WithLp.ofLp y)) = ∫⁻ z, g z :=
    (PiLp.volume_preserving_ofLp (Fin 3)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Point 2)).symm.measurableEmbedding g
  rw [← ht]
  have h := (Cube.spin R.turn.1).measurePreserving.lintegral_comp_emb
    (Cube.spin R.turn.1).toHomeomorph.measurableEmbedding
      (fun y => f (WithLp.ofLp y + R.offset))
  exact h.trans ((ht (fun z => f (z+R.offset))).trans
    (lintegral_add_right_eq_self f R.offset))

variable {κ P : Type} {F : Frame κ} {d : ℕ}
    {σ σ' : P → Flow.Family} {Z Z' : Set (P × Point 2)} {a b : P}
    (R : Rigid) (hn : (nodes (σ a)).image R.item = nodes (σ' b))
    (hz : ∀ y, (a,y) ∈ Z ↔ (b,R.point y) ∈ Z')

include hn hz

theorem grain (F : Frame κ) (m : ℕ) (j : Fin d) (y : Point 2) :
    F.grain m σ Z ((a,j),y) = F.grain m σ' Z' ((b,j),R.point y) := by
  by_cases hy : (a,y) ∈ Z
  · simp only [Frame.grain,Set.indicator_of_mem hy,Set.indicator_of_mem ((hz y).mp hy),
      R.around F m hn,Rigid.sphere]
  simp only [Frame.grain,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem (mt (hz y).mpr hy)]

theorem fair (F : Frame κ) (m : ℕ) (j : Fin d) :
    Fair volume (F.grain m σ Z) (fun _ => 1) F.bound (a,j) ↔
      Fair volume (F.grain m σ' Z') (fun _ => 1) F.bound (b,j) := by
  unfold Fair
  have he : (∫⁻ y, ‖F.grain m σ Z ((a,j),y)‖ₑ) =
      ∫⁻ y, ‖F.grain m σ' Z' ((b,j),y)‖ₑ := by
    simp only [grain R hn hz F m j]
    exact move_mass R (fun x => ‖F.grain m σ' Z' ((b,j),x)‖ₑ)
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
