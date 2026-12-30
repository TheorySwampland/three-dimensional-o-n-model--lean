module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Split

/-! Uniform slit bounds on the physical plane. The same
constant works for every placement and radius with the given
transversality, local clearance and number of marked points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Strong
open Loop.Time Rigid.Special.Axis
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "M" => planeNet G.net

theorem uniform [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hc : Corner.Circles G) (hr : Refined.Rim.Small G) (he : Lift.Tested G.vacuum M)
    (h : ∀ Y ∈ (M univ).commutant, ∃ a : ℂ, Y = a • (1 : H →L[ℂ] H)) :
    Strong.Edge.Regional G := by
  have m : Seamless M := ⟨q.planar,q.circles⟩
  have h₀ := Price.dual_empty m h
  intro b hb k
  obtain ⟨C,hC,hL⟩ := Price.inward m q.unit he hr k hb
  exact ⟨C,hC,fun _ _ _ g _ _ hA ha hd hB hD hi =>
    Price.slit q hc h₀ hC hL g hA ha hd hB hi hD⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem regional (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Strong.Edge.Regional G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hg := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hr := Refined.Rim.actual hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have he := Lift.measured hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  change Lift.Tested G.vacuum (planeNet G.net) at he
  refine uniform q hg hr he ?_
  have grid := Trace.actual_grid hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  have hj : planeNet G.net univ =
      Light.Plane.localNet hν (Light.Plane.nested_le U hW) (ht.mono_left hu) univ :=
    grid.plane isOpen_univ
  rw [hj]
  exact Recovery.Plane.Physical.irreducible hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
