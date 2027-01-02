module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Near

/-! The two near coefficients are read in the same signed representation, including the transformed insertion column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {r : ℕ} (s : F.Solvable ι N r o V)
    (W : Flow.Family → ℝ)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Eliminate (low)
open Experiment.Price (rotate)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Critical

variable {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}

local notation "τ" => rotate sp e

theorem near (hf : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (hP : ∀ g, Crosses (τ g) ((F.propagator s.ladder rfl s.climb rfl).form W))
    (hB : ∀ g, Covariant (τ g) g.2.perm g.2.sign
      (fun b i => (F.fixed N s.motor.zeroth rfl).form W (i,b)))
    (hN : ∀ g, Covariant (τ g) g.2.perm g.2.sign N.normal)
    (hD : ∀ g, Crosses (τ g) (s.twin.form W))
    (hY : ∀ (g : Group3) b j, τ g (source s W b j) = g.2.sign b • source s W (g.2.perm b) j) :
    Turn.Rigid.Near s.motor W := by
  have hK (g) := point_commute s W g (hP g) (hB g) (hN g)
  refine ⟨fun g a b j => leg s W g (hK g) a b j (hY g b j),?_⟩
  intro g b j f
  simp only [charge]
  exact dual_tip hf g (signed s W g (hK g) b j (hY g b j)) (hD g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
