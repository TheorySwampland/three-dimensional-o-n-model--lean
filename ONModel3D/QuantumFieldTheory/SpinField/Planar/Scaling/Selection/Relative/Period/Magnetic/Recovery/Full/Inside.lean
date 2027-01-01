module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Depth

/-! The narrower orbit expands to the same coefficients as the full-width branch. -/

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


variable {S K ρ hn ψ o y}
    {U V : (ι → ℝ) → A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y

omit [Fintype ι] [DecidableEq ι] in
theorem inside_widen (h : v ≤ u) (p : (ι → ℝ) × E) :
    liftLetters h S.η (inside S H ρ y p) = G p := by
  rw [inside,widen_projection]
  refine congrArg (Initial.Orbit.project ρ) (funext fun c => ?_)
  exact printed_widen S H h _ _ _

namespace Control

variable (C : Control S K ρ hn ψ o y)

include C

theorem inside_analytic (U : (ι → ℝ) → A → Mass F u) (hu : AnalyticAt ℝ U 0) :
    AnalyticAt ℝ (series U (inside S H ρ y)) 0 :=
  ((Initial.Orbit.project (F := F) (u := v) ρ).analyticAt _).comp
    (printed_analytic S H C.analytic C.base hu S.η)

theorem inside_at (D : E) : AnalyticAt ℝ (inside S H ρ y) (0,D) := by
  let f := fun p : (ι → ℝ) × E => y p.1
  have ha : AnalyticAt ℝ f (0,D) := C.analytic.comp_of_eq analyticAt_fst rfl
  have h₀ : f (0,D) = S.op.base := C.base
  have hs : AnalyticAt ℝ (fun p : (ι → ℝ) × E => printedRow S H S.η (f p) p.2) (0,D) := by
    refine AnalyticAt.pi (f := fun c p => printedRow S H S.η (f p) p.2 c) fun c => ?_
    unfold printedRow
    refine Finset.analyticAt_fun_sum _ fun θ _ => Finset.analyticAt_fun_sum _ fun s _ =>
      Finset.analyticAt_fun_sum _ fun j _ =>
        (analyticAt_const (v := S.weights.coefficient c θ s.val j)).smul ?_
    refine (topAt S H s j).analytic_product S.η S.protect S.region.small
      (p := fun i p => S.combined (f p) p.2 (S.depth s j i) (j i)) ?_
    intro i
    unfold Report.Step.combined
    have hc := analytic_apply ((S.op.analytic_scalar S.mark).comp_of_eq ha h₀)
      (show AnalyticAt ℝ (Prod.snd : (ι → ℝ) × E → E) (0,D) from analyticAt_snd)
    exact Finset.analyticAt_fun_sum _ fun z _ => analytic_apply
      ((S.op.analytic_part S.mark _ _ z).comp_of_eq ha h₀) (hc.prod analyticAt_snd)
  exact ((Initial.Orbit.project (F := F) (u := v) ρ).analyticAt _).comp hs
theorem local_widen (h : v ≤ u) (hu : AnalyticAt ℝ U 0) (i : Index n) :
    liftLetters h S.η (localJet S H ρ hn ψ y U i) = expand hn ψ (series U G) i := by
  have hw := expand_map hn ψ (C.inside_analytic H U hu) (liftLetters h S.η)
  have he : liftLetters h S.η ∘ series U (inside S H ρ y) = series U G :=
    funext fun z => inside_widen H h (z,U z)
  rw [he] at hw
  exact (congrFun hw i).symm

theorem depth_widen (h : v ≤ u) {V : E} {B : V₀}
    (hw : widen h S.η ∘ B = V) (j : ℕ) (i : Index n) :
    liftLetters h S.η (depthJet S H ρ hn ψ y V B j i) =
      expand hn ψ (run G V j) i := by
  cases j with
  | zero =>
    have h₀ : run G V 0 = fun _ => liftLetters h S.η B := by rw [← hw]; rfl
    rw [h₀,expand_const,depthJet,Power.pure,Power.pure,map_smul]
  | succ j =>
    have he : run G V (j+1) = series (run G V j) G := by
      funext z
      rw [run,Function.iterate_succ_apply']
      rfl
    rw [depthJet,he]
    exact C.local_widen H h (C.orbit_analytic V j) i

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
