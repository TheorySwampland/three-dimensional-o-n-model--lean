module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! All three pressure estimates for the physical source. The
two middle radii are chosen before the strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Real
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem actual : OnSource hν hS hp P Tip.Prices := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := Disk.rotations hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  have ho := Bridge.exterior hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hi := Bridge.actual hν hS hp (Boost.actual hν hS hp) hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hf := Wing.terminal hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  exact prices ⟨q.planar,q.circles⟩ hg q.unit hr
    (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..))
    (by linarith only [(prepare_dimension hν hS hp hP hd).2]) ho hi hf
    (fun _ hq => Level.Middle.center ⟨q.planar,q.circles⟩ hr hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
