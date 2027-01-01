module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Action

/-! Collect the exact chart data used in a single stationary update, at any common admissible width. -/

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
open Local (letter multiply)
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

structure Control : Prop where
  compatible : Compatible ρ K
  realizes : S.weights.Realizes K S.mark S.r
  marks : ∀ Y : E, Initial.Orbit.project ρ Y = Y →
    Mark.Orbit.project (Report.colors S.mark Y) = Report.colors S.mark Y
  clearance : 1 < S.clearance
  analytic : AnalyticAt ℝ y 0
  base : y 0 = S.op.base
  exact_base : S.op.base = F.slice o S.η.width
  invariant : Invariant F (printed ψ S.η o y)
  signs : Signs F (printed ψ S.η o y)
  replacement : ∃ g, ∃ r : Room F u S.η g, Substitute hn ψ S.op y r
    (exteriorRead hn ψ S.protect S.region.small S.η o y)

variable {S K ρ hn ψ o y}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y

namespace Control

variable (C : Control S K ρ hn ψ o y)
    {U : (ι → ℝ) → A → Mass F u} (hu : AnalyticAt ℝ U 0)
    (ht : ∀ᶠ z in 𝓝 0, normalized ρ S.η (U z))
include C

theorem chartAt {v : ℝ} (hv : v < 1/2) :
    Chart S.η (exteriorRead hn ψ S.protect hv S.η o y) (printed ψ S.η o y) :=
  chart hn ψ S.protect hv S.η o C.analytic

include hu ht

theorem region (hb : 1 < b) (hv : v < 1/2) :
    expand hn ψ (direct S H S.η K ∘ U) -
      expand hn ψ (fun z => Initial.Orbit.project ρ (printedRow S H S.η (y z) (U z))) ∈
      letterKernel (exteriorRead hn ψ S.protect hv S.η o y) := by
  obtain ⟨_,r,hs⟩ := C.replacement
  have ha := average_eq ρ hn ψ hu (ht.mono fun _ hz => hz.2)
  refine action_rows S H ρ K C.compatible hn ψ C.analytic C.base hu (C.chartAt S.region.small)
    (C.chartAt hv) C.invariant C.signs hb hs (fun j => C.marks _ ?_) ht C.realizes
  exact congrFun ha j

theorem one_step :
    expand hn ψ (update S K ∘ U) -
      expand hn ψ (fun z => S.action (Initial.Orbit.project ρ) (y z) (U z)) ∈ letterKernel Q₀ := by
  have he (x : Table.Map F.Tone) (D : E) :
      printedRow S S.region S.η x D = S.update x D := by
    funext c
    rw [S.update_apply]
    rfl
  have ha := C.region S.region hu ht C.clearance S.region.small
  simp_rw [he] at ha
  exact ha

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
