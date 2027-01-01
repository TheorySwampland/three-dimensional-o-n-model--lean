module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! Retain the full regional slit estimate needed for the
unbounded exterior partner. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input

open Level.Read Level.Read.Dyadic
open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Strong
open Loop.Time Rigid.Special.Axis
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem slit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Regional G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hr := Refined.Rim.actual hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have he := Lift.measured hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  change Lift.Tested G.vacuum (planeNet G.net) at he
  let m : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine regional q hg (Price.dual_empty m ?_) he hr
  have grid := Trace.actual_grid hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  have hj : planeNet G.net univ =
      Light.Plane.localNet hν (Light.Plane.nested_le U hW) (ht.mono_left hu) univ :=
    grid.plane isOpen_univ
  rw [hj]
  exact Recovery.Plane.Physical.irreducible hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Input
