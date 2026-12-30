module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! Every reconstruction of a magnetic source uses a physical
grid to which the slit estimates apply. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift

open Critical Critical.Interaction MeasureTheory NonGaussian Rigid.Special.Axis
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Measured (G : Ground H) (_ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  Tested G.vacuum (planeNet G.net)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P Measured := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hR
  have hg := Trace.actual_grid hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  exact (tested hg.exterior).congr fun ho => hg.plane ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Lift
