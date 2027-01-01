module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Probe.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Cell

/-! Use the same distinguished site, gap and blank column for both response computations. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Letter.Packet.Field.Symmetry (Compatible)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (K : Reference.Channel (width m) A) (ρ : Group3 →* Equiv.Perm A)
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)


open Iterate (along run series fiber)
open Local.Level (raw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)

variable {S K ρ hn ψ o y}
    {U : Table.Map F.Tone → A → Mass F u} {Y V : A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "G" => along (S.action π₀) y
local notation "T₀" => run G V

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hu : S.Branch (Initial.Orbit.project ρ) Y U)
    (hs : Stable S (Initial.Orbit.project ρ) Y V U)
    (hv : normalized ρ S.η V)


    [Nonempty A] {v' s : ℝ} {a : Critical.Spacing}
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Local.Margin F v v' u s a) (X : Values n (Mass F v))
    (h₁ : ∀ i, s ≤ ((layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))

local notation "χ" => Local.openTest hn ψ S.protect S.region.small S.η o y
local notation "hq" => h.inner.trans (h.outer.trans S.region.small)
local notation "W₁" => localJet S H ρ hn ψ y (U ∘ y)
local notation "W₂" => expand hn ψ (U ∘ y)

def measured (C : Control S K ρ hn ψ o y) (hu : S.Branch π₀ Y U)
    (hs : Stable S π₀ Y V U) (hz : ∀ i, constantCoeff (Z i) = 0)
    (h : Local.Margin F v v' u s a) (X : Values n (Mass F v))
    (h₁ : ∀ i, s ≤ ((layout S).scale i).val) (hs₀ : s ≤ 1)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n)) : Cell (Values n E) Site :=
  C.cell hu hs hz
    (h.total S.η S.protect (h.inner.trans (h.outer.trans S.region.small)) X)
    (h.forcing S.η S.protect (h.inner.trans (h.outer.trans S.region.small))
      X W₁ (layout S) h₁ (probability K))
    (Local.insertion S.η S.protect S.region.small h.positive_outer W₂ w χ L)
    (h.gapRead S.region.small hs₀ S.η S.protect X W₁ w χ L)
    (Local.Probe.null_probe S.η S.protect S.region.small h.positive_outer W₂ w L
      C.analytic (C.chartAt S.region.small) C.invariant)

include hv in
theorem measured_approach (B : A → Mass F v) :
    Local.Limit.Approach (C.measured H hu hs hz h X h₁ hs₀ w L)
      (fun j => derivative S K hn ψ (T₀ j))
      (fun j => compressed S ρ hn ψ y (T₀ j))
      (fun j => h.forcing S.η S.protect hq X (depthJet S H ρ hn ψ y V B j)
        (layout S) h₁ (probability K)) := by
  exact C.approach hu hs hv hz
    (h.total S.η S.protect hq X)
    (h.forcing S.η S.protect hq X W₁ (layout S) h₁ (probability K))
    (Local.insertion S.η S.protect S.region.small h.positive_outer W₂ w χ L)
    (h.gapRead S.region.small hs₀ S.η S.protect X W₁ w χ L)
    (Local.Probe.null_probe S.η S.protect S.region.small h.positive_outer W₂ w L
      C.analytic (C.chartAt S.region.small) C.invariant)
    (h.outer_limit S.η S.protect hq X
    (layout S) h₁ (probability K) (C.depth_limit H hu hs B))

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
