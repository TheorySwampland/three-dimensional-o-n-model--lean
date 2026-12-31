module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Result
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! From the axial test at fixed vacuum scale to the integrated
cost of all sufficiently thin true arcs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem integrated_of_axial
    (hb : OnSource hν hS hp P (fun G _ _ _ => ∃ B, 1 ≤ B ∧ Hinge.AxialBound G (1/200) B)) :
    OnSource hν hS hp P Hinge.Integrated := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hv := narrow hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have he := Edge.actual hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hg := Corner.circles hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := Disk.rotations hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have ha' := hb hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hj := prepares_source hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  have hΔ := prepare_dimension hν hS hp hP hd
  have h := Taper.prices q hg hr (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit)
    (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) hv he (by linarith only [hΔ.2])
  refine h.integrated q (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) hg hr hν (ht.mono_left hu) (Light.Plane.nested_le U hW)
    (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) ha' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact ⟨_,Read.slit_prepared
    (mul_nonneg (diskCost_pos Δ 1).le (pow_nonneg (zero_le_one.trans hT) _))
    (hj T hT 1 zero_lt_one)⟩

theorem integrated : OnSource hν hS hp P Hinge.Integrated :=
  integrated_of_axial hν hS hp (Read.Axis.actual hν hS hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
