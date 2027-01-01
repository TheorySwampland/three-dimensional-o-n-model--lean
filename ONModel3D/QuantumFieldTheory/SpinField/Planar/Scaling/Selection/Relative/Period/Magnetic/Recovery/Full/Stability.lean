module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Inside

/-! Tangent summability and convergence of the two update derivatives on one trajectory. -/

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
include C


include hu hs

theorem decay (hz : ∀ i, constantCoeff (Z i) = 0) :
    Summable fun k : ℕ => ‖compressed S ρ hn ψ y (U ∘ y) ^ k‖ := by
  have ht := C.trajectory hu hs
  refine restrict_decay ?_ (ht.linear_stable hn ψ hz)
  refine stable_linear hn ψ ht.branch ht.near
    (P := Center.center ρ) (y := Center.evenly (A := A) (Report.vacuum F u S.η)) ?_
  intro z w
  have hh : normalized ρ S.η (G (z,w)) := normalized_action S ρ _ _
  rw [Center.center_apply,hh.2,Center.total_apply,hh.1]

theorem compressed_limit :
    Tendsto (fun j => compressed S ρ hn ψ y (T₀ j)) atTop
      (𝓝 (compressed S ρ hn ψ y (U ∘ y))) :=
  ((C.trajectory hu hs).linear_limit hn ψ).mul_const _

theorem direct_limit :
    Tendsto (fun j => derivative S K hn ψ (T₀ j)) atTop
      (𝓝 (derivative S K hn ψ (U ∘ y))) := by
  let f := fun p : (ι → ℝ) × E => fderiv ℝ (Full.update S K) p.2
  have ha (d : E) : AnalyticAt ℝ f (0,d) :=
    (Full.analytic S K d).fderiv.comp analyticAt_snd
  exact (Iterate.continuous_action.tendsto _).comp
    ((C.trajectory hu hs).observe hn ψ (H := f) (fun _ => ha _) (ha _))

theorem depth_limit (B : A → Mass F v) :
    Tendsto (depthJet S H ρ hn ψ y V B) atTop
      (𝓝 (localJet S H ρ hn ψ y (U ∘ y))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (C.trajectory hu hs).observe hn ψ
    (fun _ => C.inside_at H _) (C.inside_at H _)

end Control

theorem letterKernel_closed (P : Probes n F u) :
    IsClosed (letterKernel (A := A) P : Set (Values n E)) := by
  change IsClosed {x : Values n E | x ∈ letterKernel P}
  simp only [mem_letterKernel,kernel,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun O =>
    isClosed_iInter fun _ => isClosed_iInter fun L => isClosed_eq ?_ continuous_const
  exact (Recovery.probe (P O) L).continuous.comp
    (continuous_pi fun j => (continuous_apply a).comp (continuous_apply j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
