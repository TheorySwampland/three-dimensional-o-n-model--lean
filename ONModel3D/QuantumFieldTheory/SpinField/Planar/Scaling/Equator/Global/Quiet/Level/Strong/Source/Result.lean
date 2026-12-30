module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! The uniform and shrinking separation estimates on every physical
grid. In particular these apply to unbounded remote observers, and
to a slit with an entire end record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop (Weight patch)
open Loop.Time
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {η : ℝ × ℝ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem narrow : OnSource hν hS hp P Narrow := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  have hs := Condition.Actual.samples r hν hS hp ha hl hd hn hu (Light.Plane.nested_le U hW) ht he
  exact narrow_grid r hν hS ha hl hn hu hW ht he hp hP hd hc hs

theorem pole_of_small (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hs : OnSource hν hS hp P (SmallPole η)) : OnSource hν hS hp P (Tip.Pole η) := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have he := narrow hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hs := hs hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact hs.integrable q he (by linarith only [(prepare_dimension hν hS hp hP hd).2])
    (fun _ => Sphere.vector_norm ..) hw hη hn

theorem strong_of_small (hw : Weight η) (hη : tsupport η ⊆ patch) (hn : 0 ≤ η)
    (hs : OnSource hν hS hp P (SmallPole η)) (hlate : OnSource hν hS hp P (Tip.Late η)) :
    OnSource hν hS hp P (Level.Strong η) := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have he := narrow hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hs := hs hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hl' := hlate hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := turns hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact hs.strong q he hl' (by linarith only [(prepare_dimension hν hS hp hP hd).2])
    (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..)) hr hw hη hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
