module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Inside

/-! The selected stationary letter has unit total and satisfies the full private equation on the smaller cube. -/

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

namespace Control

variable (C : Control S K ρ hn ψ o y)
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)
include C hb

theorem branch_analytic : AnalyticAt ℝ (B ∘ y) 0 :=
  hb.1.comp_of_eq C.analytic C.base

theorem branch_normalized : ∀ᶠ z in 𝓝 0, normalized ρ S.η ((B ∘ y) z) := by
  have he := C.analytic.continuousAt.tendsto
  rw [C.base] at he
  exact he.eventually (Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.total hb)

theorem branch_fixed : B ∘ y =ᶠ[𝓝 0] series (B ∘ y) G := by
  have he := C.analytic.continuousAt.tendsto
  rw [C.base] at he
  exact (he.eventually hb.2.1).mono fun _ hh => hh.symm

theorem branch_widen (h : v ≤ u) (i : Index n) :
    liftLetters h S.η (localJet S H ρ hn ψ y (B ∘ y) i) = expand hn ψ (B ∘ y) i := by
  rw [C.local_widen H h (C.branch_analytic hb),
    ← expand_congr hn ψ (C.branch_analytic hb) (C.branch_fixed hb)]

theorem branch_sum (h : v ≤ u) :
    ∑ a, letter (localJet S H ρ hn ψ y (B ∘ y)) a =
      Power.pure 1 (Report.vacuum F v S.η) := by
  let W := B ∘ y
  have ha := C.branch_analytic hb
  have hx (c : A) : AnalyticAt ℝ (fun z => W z c) 0 := letter_analytic ha c
  have hs : (∑ a, letter (expand hn ψ W) a) = Power.pure 1 (Report.vacuum F u S.η) := by
    have he : (fun z => ∑ a, W z a) =ᶠ[𝓝 0] fun _ => Report.vacuum F u S.η :=
      (C.branch_normalized hb).mono fun _ hh => hh.1
    have hh := expand_congr hn ψ (Finset.analyticAt_fun_sum _ fun a _ => hx a) he
    rw [expand_sum hn ψ hx,expand_const] at hh
    simpa only [show ∀ c, expand hn ψ (fun z => W z c) = letter (expand hn ψ W) c from
      fun c => expand_letter hn ψ ha c] using hh
  funext i
  apply widen_injective h S.η
  rw [Finset.sum_apply,map_sum,Power.pure,map_smul,
    show widen h S.η (Report.vacuum F v S.η) = Report.vacuum F u S.η from
      reprice_vacuum h (le_refl S.η.val)]
  have he := congrFun hs i
  rw [Finset.sum_apply] at he
  refine Eq.trans (sum_congr rfl fun a _ => ?_) he
  exact congrFun (C.branch_widen H hb h i) a

theorem branch_row (h : v ≤ u) (h₁ : 1 < b)
    (L : Layout F v v (Report.zone m S.r).card)
    (hc : L.center = (layout S).center) (hs : L.scale = (layout S).scale) (c : A) :
    let W := localJet S H ρ hn ψ y (B ∘ y)
    (∑ a : Child m S.r → A, probability K c a •
      multiply n (L.product S.η S.protect (h.trans_lt S.region.small))
        (fun i => letter W (a i))) - letter W c ∈
      kernel (exteriorRead hn ψ S.protect (h.trans_lt S.region.small) S.η o y) := by
  intro W
  have h₀ := C.branch_analytic hb
  have he := C.region H h₀ (C.branch_normalized hb) h₁ (h.trans_lt S.region.small)
  have hh := mem_letterKernel.mp he c
  change letter (expand hn ψ (direct S H S.η K ∘ B ∘ y)) c - letter W c ∈ _ at hh
  rw [entry_eq H h₀,entry] at hh
  refine Eq.mp (congrArg (fun D => D - letter W c ∈ kernel
    (exteriorRead hn ψ S.protect (h.trans_lt S.region.small) S.η o y)) ?_) hh
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  have hp : (fun i => letter (expand hn ψ (B ∘ y)) (a i)) =
      fun i j => widen h S.η (letter W (a i) j) :=
    funext fun i => funext fun j => (congrFun (C.branch_widen H hb h j) (a i)).symm
  rw [hp]
  exact widen_jet h S.η S.protect S.region.small (grid S H) L hc hs _

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
