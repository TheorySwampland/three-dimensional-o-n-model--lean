module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Symbol

/-! Identify the insertion coefficients of the signed point solution with the measured charge of the motor. -/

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
    (g : Group3)

local notation "T" => rotate sp e g

open Acceleration.Start
open Local (amplitude amplitude_apply)

def upperPart (b : Fin 2) (j : Fin r) (i : κ) :=
  solve ((field s W)⁻¹ʳ) (source s W b j) (.inl i)

theorem charge (b : Fin 2) (j : Fin r) (a : Fin F.ends.count) :
    (Contact.dual s.motor).form W (a,b,j) =
      amplitude F (times (s.twin.form W) (upperPart s W b j)) a := by
  rw [amplitude_apply]
  change (∑ k : κ, (∑ l : κ, s.twin.form W (k,l) * s.motor.near.form W (.inl l,b,j)) *
    F.ends.right k a) = _
  simp only [response,upperPart,times]

theorem point_commute (hP : Crosses T ((F.propagator s.ladder rfl s.climb rfl).form W))
    (hB : Covariant T g.2.perm g.2.sign (fun b i => (F.fixed N s.motor.zeroth s.motor.zeroth_weight).form W (i,b)))
    (hN : Covariant T g.2.perm g.2.sign N.normal) :
    Commute (outside T g.2.perm g.2.sign) ((field s W)⁻¹ʳ) :=
  inverse_commute (orthogonal sp e g) (Turn.Rigid.sign_square g) hP hB hN

theorem signed (hK : Commute (outside T g.2.perm g.2.sign) ((field s W)⁻¹ʳ)) (b : Fin 2) (j : Fin r)
    (hY : T (source s W b j) = g.2.sign b • source s W (g.2.perm b) j) :
    T (upperPart s W b j) = g.2.sign b • upperPart s W (g.2.perm b) j :=
  vector hK hY

theorem leg (hK : Commute (outside T g.2.perm g.2.sign) ((field s W)⁻¹ʳ)) (a b : Fin 2) (j : Fin r)
    (hY : T (source s W b j) = g.2.sign b • source s W (g.2.perm b) j) :
    s.motor.near.form W (.inr a,b,j) = g.2.sign b * g.2.sign a * s.motor.near.form W (.inr (g.2.perm a),g.2.perm b,j) := by
  rw [response,response]
  exact point hK hY (Turn.Rigid.sign_square g) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
