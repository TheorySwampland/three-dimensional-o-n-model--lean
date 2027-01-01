module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Disk
import Mathlib.Tactic.Positivity

/-! Pass the common pressure and prediction estimates to every
fixed translated chart on the original iterated filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family (ℕ × ℕ) A ν m}

open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ℕ} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

open Critical QFTInfra.Foundation
open Planar.Recovery (Cut)
open Planar.Recovery.Cell (Row atom)
open Planar.Recovery.Strong.Mesh (field)
open Shield.Frontier (Bounded)
open Spherical.Pressure (Tower)
open scoped Topology
local notation "axis" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 750000 in
theorem Disk.price (a : Disk y t j v R C) {l : ℕ}
    (hr : ∀ᶠ i in atTop, Extract.Plane (f.rows (j,i)) (y.P (j,i)) v l) :
    ∀ᶠ i in atTop, Energy.Density ν (snapshot y t (j,i) v l).toMeasure (y.L (j,i))
      (m+R+1) (exp (Energy.volume R*(2*C+12))) := by
  have ht := tables a.positive a.upper a.tiny a.capacity a.orbit a.point a.follow a.interior
    a.reflection a.conformal a.punctured a.short a.sensors a.measurable a.bounded a.paired a.entries
  have hp := a.positive
  have hz := a.partition
  have hH := a.upper
  let M := (((3/2:ℝ)^(box a.r).card*2)*a.p/a.orbit.Z 0 (a.point 0))
  have hC : M*(3*(2*boxCost a.H a.n*a.orbit.Z 0 (a.point 0)/a.p)) ≤
      exp (Energy.volume R*(2*C+12)) := by
    unfold M
    rw [cancellation hp hz]
    exact price_volume a.cells a.initial a.terminal
  refine transfer (ρ := fun i => (snapshot y t (j,i) v l).toMeasure)
    (L := fun i => y.L (j,i)) (n := m+R+1) (by unfold M; positivity)
    (by unfold boxCost; positivity) hC a.raw a.tend a.sensors a.complete ht ?_ a.cover ?_
  · filter_upwards [a.reaches,a.small] with i hi hs
    exact ⟨outer_measurable y hi hp,unit y hi hp hs,outside y hi _⟩
  filter_upwards [a.reaches,a.denominator,hr] with i hi hn h
  intro X hx _
  rw [snapshot_eq y t _ h]
  exact bound y t hi h hp hz hn hx

def Disks (C : ℝ) :=
  ∀ v R, ∀ᶠ j in atTop, Nonempty (Disk y t j v R C)

theorem density (h : Disks y t C) (hc : y.Covers axis) :
    y.Density t axis (2*C+12) := by
  intro v l R _
  have hh : ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      Extract.Plane (f.rows (j,i)) (y.P (j,i)) v l := hc v l
  change ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ g : Extract.Plane (f.rows (j,i)) (y.P (j,i)) v l,
    Energy.Density ν (y.field t g).joint.toMeasure (y.L (j,i))
      (m+R+1) (exp (Energy.volume R*(2*C+12)))
  filter_upwards [hh,h v R] with j hj h₁
  obtain ⟨a⟩ := h₁
  filter_upwards [a.price y t hj] with i hi
  exact fun _ => hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
