module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Congruence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Stable

/-! Both the value and the full derivative along the contracted orbit agree with the finite ordinary private iteration. -/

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

include hu hs in
theorem trajectory : Iterate.Orbit G T₀ (U ∘ y) := by
  obtain ⟨s,ε,hc,_,h₁,h₂⟩ := hs
  exact Iterate.parameter hc (S.analytic_action π₀) hu.1 hu.2.1 h₁ h₂ C.analytic C.base

theorem orbit_analytic (V : E) (j : ℕ) : AnalyticAt ℝ (run G V j) 0 := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih =>
    have he : run G V (j+1) = fun z => S.action π₀ (y z) (run G V j z) := by
      funext z
      rw [run,Function.iterate_succ_apply']
      rfl
    rw [he]
    exact C.next_analytic _ ih

omit C [Fintype ι] [DecidableEq ι] in
include hv in
theorem orbit_normalized (j : ℕ) (z : ι → ℝ) : normalized ρ S.η (T₀ j z) := by
  cases j with
  | zero => exact hv
  | succ j =>
    rw [run,Function.iterate_succ_apply']
    exact normalized_action S ρ _ _

include hv

theorem equivalent (j : ℕ) :
    expand hn ψ (T₀ j) - expand hn ψ (fun _ => raw S K V j) ∈ letterKernel Q₀ := by
  induction j with
  | zero =>
    change expand hn ψ (fun _ => V) - expand hn ψ (fun _ => V) ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ j ih =>
    have ht := C.orbit_analytic V j
    have hd := C.one_step ht (.of_forall (orbit_normalized (y := y) hv j))
    have he := update_congr S K hn ψ ht analyticAt_const (C.chartAt S.region.small)
      C.invariant ih
    have h := (letterKernel Q₀).add_mem ((letterKernel Q₀).neg_mem hd) he
    rw [neg_sub,sub_add_sub_cancel] at h
    have heq : T₀ (j+1) = fun z => S.action π₀ (y z) (T₀ j z) := by
      funext z
      rw [run,Function.iterate_succ_apply']
      rfl
    rw [heq,raw]
    exact h

theorem equivalent_derivative (j : ℕ) (D : Values n E) :
    derivative S K hn ψ (T₀ j) D - derivative S K hn ψ (fun _ => raw S K V j) D ∈
      letterKernel Q₀ :=
  derivative_congr S K hn ψ (C.orbit_analytic V j) analyticAt_const
    (C.chartAt S.region.small) C.invariant (C.equivalent hv j)
    (by rw [sub_self]; exact Submodule.zero_mem _)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
