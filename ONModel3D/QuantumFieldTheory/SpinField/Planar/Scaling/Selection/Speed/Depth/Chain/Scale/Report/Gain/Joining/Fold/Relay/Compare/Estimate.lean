module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Prove both prices on the exact exterior difference, including the last index and the initial reveal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Stress.Fixed Stress.Fixed.Construction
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


def Close (h : Layout.Context K N j B n p R ρ F d.book ε r)
    (hi : i ≤ n) (P : Sensor A 0 L) (f f' : Readout A Direction m N j ρ)
    (g g' : Readout A ℝ m N j ρ) (δ : ℝ) :=
  ∀ z (X : Observable), IsBoundedObservable X → DependsOn X (box W : Set Site) →
    |∫ σ, ((h.outside hi f g z).reading P z₀ -
      (h.outside hi f' g' z).reading P z₀) σ * X σ ∂d.ν.toMeasure| ≤ δ*prediction X W

theorem estimate (hν : IsFreeBoundaryState betaChi d.ν) (hm : Measured P d.ν Q)
    (hD : TreeJet.Layout.budget m N ≤ D) (hs : StableLaw K D j d.k d.r χ d.η Q)
    (h : Layout.Context K N j B n p R ρ F d.book ε r) (hi : i ≤ n)
    (hu : Reading d p v (u i) (a i) M) (hr : Reading d p v f g M')
    (hδ : 0 ≤ δ) (hc : Close h hi P (u i) f (a i) g δ) (z : κ) :
    Rated (h.system Q u a) d (h.plan.panel h.interior P i) ((h.system Q u a).outside i z-(h.outside hi f g z).value) d.k
      (signed d M + signed d M') (expense d M + expense d M') ∧
    Rated (h.system Q u a) d (h.plan.panel h.interior P i) ((h.system Q u a).outside i z-(h.outside hi f g z).value) 0
      (δ*d.u.M₀) (expense d M + expense d M') := by
  rw [h.system_terminal Q u a hi]
  have he := (hu.rated (u := u) (a := a) hν hm hD hs h hi z).sub
    (hr.rated hν hm hD hs h hi z)
  refine ⟨he,?_⟩
  exact price hν hm (hu.zero h hi z) (hr.zero h hi z)
    (h.remote hi (u i) (a i) P z) (h.remote hi f g P z)
    (Relative.uses h.plan h.interior P hi) (h.plan.housed h.interior P hi)
    (h.plan.previous_le L i) (h.plan.reference h.interior P hi)
    (h.plan.dominates h.interior P d.u.forward hi) hδ he.guard (hc z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
