module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Readout

/-! A physical probe on the upper jet represents the measured derivative in the lower-jet cell. -/

@[expose] public section
noncomputable section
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

open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
variable {M₁ : ℕ} {hk : n+1 ≤ M₁} {φ : QuotientRing ι Z M₁ →ₐ[ℝ] RealJet (n+1)}
    (C' : Control S K ρ hk φ o y)
local notation "Q₁" => exteriorRead hk φ S.protect S.region.small S.η o y
local notation "g" => Cylinder.observation S.protect h.positive_outer S.region.small S.η o U

include C' in
theorem balance {a' : ℝ} {x : ℕ → Values n E} {D : Values n E}
    (hf : Fine (C.measured H hu hs hz h X h₁ hs₀ w L) x a')
    (hr : Response (C.measured H hu hs hz h X h₁ hs₀ w L) D
      (L (Jet.dot n (pair (Q₁ Placement.empty) (multiply (n+1)
        (((Local.chamber F h.positive_outer w.1 0).layout S.region.small).product S.η
          S.protect S.region.small)
        (fun i => letter (expand hk φ (U ∘ y)) (Local.Probe.labels w i))))))) :
    a' = L (RealJet.dot n (φ (read Z M₁ (Magnetic.Germ.formal (g w ∘ y))))) := by
  have he := hf.balance hr
  rw [C'.chamber_read hu h.positive_outer w] at he
  exact he

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
