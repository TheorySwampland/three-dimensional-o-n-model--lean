module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the signed price for any terminal menu from the same measured table and the actual preceding panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Flow.Mark (Book)
open Relay.Layout (Readout wall mark batch)
open TreeJet (Model Menu Measured StableLaw Located fare_reference)
open scoped Classical Topology

attribute [local instance] Panel.finite

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L D : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {ε H M M' δ c : ℝ} {F : Flow.Frame κ} {d : Fee κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f f' : Readout A Direction m N j ρ} {g g' : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F d.book ε r} {hi : i ≤ n}

local notation "v" => Layout.level F.ratio r i
local notation "W" => wall L B R r i
local notation "z₀" => center 0 L p
local notation "χ" => Layout.precision d.u

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq κ] {u : ℕ → Readout A Direction m N j ρ} {a : ℕ → Readout A ℝ m N j ρ}


def signed (d : Fee κ) (M : ℝ) :=
  total d (Layout.precision d.u) d.u.H (M^d.u.l)

def expense (d : Fee κ) (M : ℝ) := d.u.H*M^d.u.l

theorem Reading.rated (hν : IsFreeBoundaryState betaChi d.ν) (hm : Measured P d.ν Q)
    (hD : TreeJet.Layout.budget m N ≤ D) (hs : StableLaw K D j d.k d.r χ d.η Q)
    (h : Layout.Context K N j B n p R ρ F d.book ε r) (hi : i ≤ n)
    (hr : Reading d p v f g M) (z : κ) :
    Rated (h.system Q u a) d (h.plan.panel h.interior P i) (h.outside hi f g z).value d.k (signed d M) (expense d M) := by
  refine count (hr.bound h hi z) (Layout.precision_pos d.u).le
    (h.remote hi f g P z) (h.stable hi f g P hD hs z) ?_
  intro l
  rw [h.plan.reference h.interior P hi]
  exact fare_reference _ _ hν hm _ (h.plan.wall_pos L ((Nat.sub_le i 1).trans hi))
    d.u.forward (h.plan.housed h.interior P hi) _ l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
