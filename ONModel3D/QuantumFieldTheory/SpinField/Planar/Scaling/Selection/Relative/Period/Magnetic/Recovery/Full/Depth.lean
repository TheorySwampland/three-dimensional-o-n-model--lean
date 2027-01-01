module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Input

/-! The contracted finite-depth graph in the smaller cube represents the raw private iteration. -/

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
open Local.Level (raw track)

local notation "π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "G" => along (S.action π₀) y
local notation "V₀" => (A → Mass F v)

def inside (p : (ι → ℝ) × E) : V₀ :=
  Initial.Orbit.project ρ (printedRow S H S.η (y p.1) p.2)

def localJet (U : (ι → ℝ) → A → Mass F u) :=
  expand hn ψ (series U (inside S H ρ y))

def depthJet (V : E) (B : V₀) : ℕ → Values n V₀
  | 0 => Power.pure 1 B
  | j+1 => localJet S H ρ hn ψ y (run G V j)

def entry (W : Values n E) (c : A) : Values n (Mass F v) :=
  ∑ a : Child m S.r → A, probability K c a • Local.multiply n
    ((grid S H).product S.η S.protect S.region.small) (fun i => letter W (a i))

variable {S K ρ hn ψ o y}
    {U V : (ι → ℝ) → A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y

theorem entry_eq (hu : AnalyticAt ℝ U 0) (c : A) :
    letter (expand hn ψ (direct S H S.η K ∘ U)) c =
      entry S H K (expand hn ψ U) c := by
  rw [← expand_letter hn ψ (direct_analytic S H hu S.η K)]
  let x (a : Child m S.r → A) (i : Child m S.r) (z : ι → ℝ) := U z (a i)
  have hx (a : Child m S.r → A) (i : Child m S.r) : AnalyticAt ℝ (x a i) 0 :=
    letter_analytic hu _
  let f := (grid S H).product S.η S.protect S.region.small
  have hf (a : Child m S.r → A) : AnalyticAt ℝ (fun z => f (fun i => x a i z)) 0 :=
    f.analyticAt.comp (AnalyticAt.pi (hx a))
  change expand hn ψ (fun z => ∑ a : Child m S.r → A, probability K c a •
    f (fun i => x a i z)) = _
  rw [expand_weighted hn ψ (probability K c) hf,entry]
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  rw [← Local.multiply_expand hn ψ _ _ (hx a)]
  exact congrArg (multiply n f) (funext fun i => expand_letter hn ψ hu (a i))

namespace Control

variable (C : Control S K ρ hn ψ o y)

include C

theorem direct_transfer (hv : v < 1/2) (hu : AnalyticAt ℝ U 0) (hw : AnalyticAt ℝ V 0)
    (he : expand hn ψ U - expand hn ψ V ∈ letterKernel Q₀) :
    expand hn ψ (direct S H S.η K ∘ U) - expand hn ψ (direct S H S.η K ∘ V) ∈
      letterKernel (exteriorRead hn ψ S.protect hv S.η o y) := by
  refine mem_letterKernel.mpr fun c => ?_
  change letter (expand hn ψ (direct S H S.η K ∘ U)) c -
    letter (expand hn ψ (direct S H S.η K ∘ V)) c ∈ _
  rw [entry_eq H hu,entry_eq H hw,entry,entry,← sum_sub_distrib]
  refine (kernel _).sum_mem fun a _ => ?_
  rw [← smul_sub]
  exact (kernel _).smul_mem _ (Local.Level.word (C.chartAt S.region.small) (C.chartAt hv)
    C.invariant (grid S H) S.protect S.region.small he a)
theorem depth_equivalent (h : v ≤ u) (hb : 1 < b) {V₁ : E} {B : V₀}
    (hnorm : normalized ρ S.η V₁) (hw : widen h S.η ∘ B = V₁) (j : ℕ) :
    depthJet S H ρ hn ψ y V₁ B j - expand hn ψ (fun _ => track S K h H B j) ∈
      letterKernel (exteriorRead hn ψ S.protect (h.trans_lt S.region.small) S.η o y) := by
  cases j with
  | zero =>
    rw [depthJet,track,expand_const,sub_self]
    exact Submodule.zero_mem _
  | succ j =>
    have hv := h.trans_lt S.region.small
    have hd := C.direct_transfer H hv (C.orbit_analytic V₁ j) analyticAt_const
      (C.equivalent hnorm j)
    have hc := C.region H (C.orbit_analytic V₁ j)
      (.of_forall (orbit_normalized (y := y) hnorm j)) hb hv
    have he := (letterKernel (exteriorRead hn ψ S.protect hv S.η o y)).add_mem
      ((letterKernel _).neg_mem hc) hd
    rw [neg_sub,sub_add_sub_cancel] at he
    have hh : track S K h H B (j+1) = direct S H S.η K (raw S K V₁ j) := by
      rw [← hw,← Local.Level.track_eq S K h H B j,track]
      rfl
    rw [hh]
    exact he

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
