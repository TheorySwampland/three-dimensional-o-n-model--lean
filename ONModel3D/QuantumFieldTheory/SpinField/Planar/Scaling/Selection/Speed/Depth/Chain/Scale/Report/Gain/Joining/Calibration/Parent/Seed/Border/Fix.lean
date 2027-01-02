module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Reply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Rotation

/-! The vacuum row is fixed, so both transposed factors in the measured far response preserve a fixed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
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
    (g : Group3)

local notation "T" => rotate sp e g

theorem vacuum_commute
    (hP : Crosses T ((F.propagator s.ladder rfl (F.flat o) rfl).form W))
    (hB : T (fun i => (F.hollowed o).form W (i,0)) = fun i => (F.hollowed o).form W (i,0))
    (hN : Covariant T (Equiv.refl (Fin 1)) (fun _ => 1) (fun _ => N.vacuum)) :
    Crosses T (principalPart s W) := by
  have hB' : Covariant T (Equiv.refl (Fin 1)) (fun _ => 1)
      (fun a i => (F.hollowed o).form W (i,a)) := by
    intro b
    rw [show b = 0 from Subsingleton.elim _ _,one_smul]
    exact hB
  exact principal (inverse_commute (orthogonal sp e g) (fun _ => one_mul _) hP hB' hN)

theorem reply_fixed (hM : Crosses T (principalPart s W)) (hD : Crosses T (s.twin.form W))
    (j : Fin r) (hY : T (tail s W j) = tail s W j) :
    T (replyVector s W j) = replyVector s W j :=
  hM.back_fixed (orthogonal sp e g) (onto sp e g)
    (hD.back_fixed (orthogonal sp e g) (onto sp e g) hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
