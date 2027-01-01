module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Congruence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Parameter

/-! Differentiate the tested update along any projected tangent vector at the selected arc. -/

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

open Iterate (along fiber series)

local notation "π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "G" => along (S.action π₀) y

def rawLinear (U : (ι → ℝ) → A → Mass F u) : Values n E →L[ℝ] Values n E :=
  apply (expand hn ψ (series U (fiber G)))

def compressed (U : (ι → ℝ) → A → Mass F u) : Values n E →L[ℝ] Values n E :=
  rawLinear S ρ hn ψ y U * Center.projection ρ

variable {S K ρ hn ψ o y}
    {U : (ι → ℝ) → A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hu : AnalyticAt ℝ U 0) (ht : ∀ᶠ z in 𝓝 0, normalized ρ S.η (U z))

include C

theorem analytic_along (V : E) : AnalyticAt ℝ G (0,V) :=
  analytic_pair (f := S.action π₀) (x := y ∘ Prod.fst) (w := Prod.snd)
    (d := (0,V)) (S.analytic_action π₀ V)
    (C.analytic.comp_of_eq analyticAt_fst rfl) analyticAt_snd C.base

theorem pair_letter (O : Family) (c : A) (D : Values n E) :
    pair (Q₀ O) (letter D c) =
      pair (expand hn ψ (fun z => (Slot.pairing S.protect S.region.small S.η O o (y z)).comp
        (ContinuousLinearMap.proj c : E →L[ℝ] Mass F u))) D := by
  let L := (ContinuousLinearMap.compL ℝ E (Mass F u) ℝ).flip (ContinuousLinearMap.proj c)
  have ha := (Slot.pairing_analytic S.protect S.region.small S.η O o _).comp C.analytic
  rw [← show L ∘ (Slot.pairing S.protect S.region.small S.η O o ∘ y) =
    (fun z => (Slot.pairing S.protect S.region.small S.η O o (y z)).comp
      (ContinuousLinearMap.proj c : E →L[ℝ] Mass F u)) from rfl,expand_map hn ψ ha]
  rfl

include ht hu

omit C hu [Fintype ι] [DecidableEq ι] in
theorem vary [Nonempty A] (D : Values n E) (j : Index n) (t : ℝ) :
    ∀ᶠ z in 𝓝 0, normalized ρ S.η (path U (Center.projection ρ D j) t z) := by
  filter_upwards [ht] with z hz
  constructor
  · simp only [path,Pi.add_apply,Pi.smul_apply,sum_add_distrib,← Finset.smul_sum,
      Center.projection_sum,smul_zero,add_zero,hz.1]
  rw [path,map_add,map_smul,Center.projected,hz.2]

set_option maxHeartbeats 1200000 in
theorem variation [Nonempty A] (D : Values n E) :
    derivative S K hn ψ U (Center.projection ρ D) -
      compressed S ρ hn ψ y U D ∈ letterKernel Q₀ := by
  refine mem_letterKernel.mpr fun c => mem_kernel.mpr fun O ho => ?_
  change pair (Q₀ O) (letter (derivative S K hn ψ U (Center.projection ρ D)) c -
    letter (compressed S ρ hn ψ y U D) c) = 0
  rw [pair_sub,sub_eq_zero,C.pair_letter,C.pair_letter]
  have hf : AnalyticAt ℝ (fun p : (ι → ℝ) × E => update S K p.2) (0,U 0) :=
    (Full.analytic S K _).comp analyticAt_snd
  have hg := C.analytic_along (U 0)
  have hh := (Slot.pairing_analytic S.protect S.region.small S.η O o _).comp C.analytic
  let L : E →L[ℝ] Mass F u := ContinuousLinearMap.proj c
  have hl := Slot.analytic_comp hh (analyticAt_const (v := L))
  have ha := (Full.analytic S K (U 0)).fderiv.comp hu
  have hb := Iterate.series_analytic hu (Iterate.fiber_analytic hg)
  refine linear_response hn ψ hu hf hg hl ha hb (.of_forall fun z =>
    (Full.analytic S K (U z)).differentiableAt.hasFDerivAt) ?_ (Center.projection ρ D) ?_
  · have hp : Tendsto (fun z => (z,U z)) (𝓝 0) (𝓝 (0,U 0)) :=
      tendsto_id.prodMk_nhds hu.continuousAt.tendsto
    exact (hp.eventually hg.eventually_analyticAt).mono fun z hz => Iterate.fiber_deriv hz
  intro j
  exact .of_forall fun t => C.reading O ho c
    (show AnalyticAt ℝ (path U (Center.projection ρ D j) t) 0 from hu.add analyticAt_const)
    (vary ht D j t)
theorem compressed_mem [Nonempty A] (D : Values n E) (hd : D ∈ letterKernel Q₀) :
    compressed S ρ hn ψ y U D ∈ letterKernel Q₀ := by
  have hp := projection_mem (C.chartAt S.region.small) C.signs S.protect ρ hd
  have ha := derivative_mem S K hn ψ hu (C.chartAt S.region.small) C.invariant hp
  have he := (letterKernel Q₀).sub_mem ha (C.variation hu ht D)
  rwa [sub_sub_cancel] at he

theorem compare_derivative [Nonempty A] (D : Values n E) :
    derivative S K hn ψ U (Center.projection ρ D) -
      compressed S ρ hn ψ y U (Center.projection ρ D) ∈ letterKernel Q₀ := by
  have hp : Center.projection ρ (Center.projection ρ D) = Center.projection ρ D :=
    funext fun _ => Center.idempotent ρ _
  change derivative S K hn ψ U _ -
    rawLinear S ρ hn ψ y U (Center.projection ρ (Center.projection ρ D)) ∈ _
  rw [hp]
  exact C.variation hu ht D

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
