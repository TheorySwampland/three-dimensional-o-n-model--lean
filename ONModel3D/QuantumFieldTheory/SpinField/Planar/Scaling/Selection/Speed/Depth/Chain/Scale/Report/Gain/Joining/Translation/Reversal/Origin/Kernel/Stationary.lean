module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! Specialize the exact stationary channel identity with the same exterior graph on the attracting branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel

open Network Network.Flow Finset Filter
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing complexSeries)
open Slot (Mass)
open Scaling.Selection.Letter.Period
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery
open Scaling.Selection.Letter.Period.Magnetic.Germ (formal specialize)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {u Δ σ : ℝ} {n m d M : ℕ}
    {S : Report.Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {D : Fin d → MvPowerSeries (Fin d) ℝ}
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {γ : ℝ → Fin d → ℝ}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}
    {O : Flow.Family} (hO : Exterior F u O)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)

local notation "U" => B ∘ ξ
local notation "Ψ" => Slot.pairing S.protect S.region.small S.η O o

set_option maxHeartbeats 1300000

variable {hn : n ≤ M} {ψ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n}
    (C : Full.Step.Control S K ρ hn ψ o ξ)

include hb C hO in
theorem stationary_coeff (c : A) :
    specialize ψ (formal (fun z => Ψ (ξ z) (Full.update S K (U z) c))) =
      specialize ψ (formal (fun z => Ψ (ξ z) (U z c))) := by
  refine (C.reading O hO c (C.branch_analytic hb) (C.branch_normalized hb)).trans ?_
  refine congrArg (specialize ψ) (Magnetic.Germ.congr ?_)
  filter_upwards [C.branch_fixed hb] with z hz
  exact congrArg (fun v : A → Mass F u => Ψ (ξ z) (v c)) hz.symm

include hb C in
theorem stationary_analytic :
    ∀ᶠ z in 𝓝 0, ∀ O c,
      AnalyticAt ℝ (fun t => Slot.pairing S.protect S.region.small S.η O o (ξ t)
        (Full.update S K (U t) c)) z ∧
      AnalyticAt ℝ (fun t => Slot.pairing S.protect S.region.small S.η O o (ξ t)
        (U t c)) z := by
  filter_upwards [C.analytic.eventually_analyticAt,(C.branch_analytic hb).eventually_analyticAt]
    with z hz hU O c
  have hq := (Slot.pairing_analytic S.protect S.region.small S.η O o _).comp hz
  let p : (A → Mass F u) →L[ℝ] Mass F u := ContinuousLinearMap.proj c
  exact ⟨Flow.analytic_apply hq ((p.analyticAt _).comp ((Full.analytic S K _).comp hU)),
    Flow.analytic_apply hq ((p.analyticAt _).comp hU)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel
end
