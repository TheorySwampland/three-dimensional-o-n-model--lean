module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Ring

/-! Small-frame prices for every source. The two-shoulder form
uses a fixed chart and accepts any orientation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra (join)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x : H}
    {N V R : Set ℂ} {c : ℂ} {u : Circle} {s d C K b β : ℝ} {k : ℕ}

local notation "𝓜" => planeNet G.net

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop.Time

theorem Sides.fee (h : Sides N c u s) (hp : Measures x M K b (1/100000) 2 C)
    (hc : ‖c‖ ≤ 4) (hs : 24*s ≤ K*b)
    (ho : IsOpen V) (hv : V ⊆ closedBall c (6*s)) (hd : Disjoint N V) :
    frameCharge x M N (ball c (24*s)) V ≤ ENNReal.ofReal C := by
  exact hp hc hs h.chart ho (by rwa [show 24*s/4 = 6*s by ring]) hd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem priced (h : OnSource hν hS hp P Caps)
    (hg : OnSource hν hS hp P (fun G _ _ _ => Regional G)) : OnSource hν hS hp P Priced := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have he := h hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hg := hg hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := Disk.rotations hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact price q hr hg he (prepare_dimension hν hS hp hP hd) fun _ => Sphere.vector_norm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
