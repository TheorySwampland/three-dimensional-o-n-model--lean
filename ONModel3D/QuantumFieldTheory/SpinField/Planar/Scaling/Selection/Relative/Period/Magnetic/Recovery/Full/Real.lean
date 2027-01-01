module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Control

/-! The constant coefficient of one jet equality gives the real update on every normalized equivariant letter graph. -/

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

variable {S K ρ hn ψ o y}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "π₀" => Initial.Orbit.project (F := F) (u := u) ρ

namespace Control

variable (C : Control S K ρ hn ψ o y)
    {U : (ι → ℝ) → A → Mass F u} (hu : AnalyticAt ℝ U 0)
    (ht : ∀ᶠ z in 𝓝 0, normalized ρ S.η (U z))
include C

open Magnetic.Germ (specialize formal)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue_read)

omit C in
theorem analytic_pair {D B T : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : B → T → T} {x : D → B} {w : D → T} {b : B} {d : D}
    (hf : AnalyticAt ℝ (fun p : B × T => f p.1 p.2) (b,w d))
    (hx : AnalyticAt ℝ x d) (hw : AnalyticAt ℝ w d) (he : x d = b) :
    AnalyticAt ℝ (fun z => f (x z) (w z)) d := by
  subst b
  exact hf.comp_of_eq (hx.prod hw) rfl

theorem next_analytic (U : (ι → ℝ) → A → Mass F u) (hu : AnalyticAt ℝ U 0) :
    AnalyticAt ℝ (fun z => S.action π₀ (y z) (U z)) 0 :=
  analytic_pair (f := S.action π₀) (S.analytic_action π₀ (U 0)) C.analytic hu C.base

theorem reading (O : Family) (hO : Exterior F u O) (c : A)
    (hu : AnalyticAt ℝ U 0) (ht : ∀ᶠ z in 𝓝 0, normalized ρ S.η (U z)) :
    specialize ψ (formal (fun z => Slot.pairing S.protect S.region.small S.η O o
      (y z) (update S K (U z) c))) =
    specialize ψ (formal (fun z => Slot.pairing S.protect S.region.small S.η O o
      (y z) (S.action π₀ (y z) (U z) c))) := by
  have hh := mem_kernel.mp (mem_letterKernel.mp (C.one_step hu ht) c) O hO
  let D := update S K ∘ U
  let B := fun z => S.action π₀ (y z) (U z)
  have hd : AnalyticAt ℝ D 0 := (Full.analytic S K _).comp hu
  have hb : AnalyticAt ℝ B 0 := C.next_analytic U hu
  change pair (Q₀ O) (letter (expand hn ψ D) c - letter (expand hn ψ B) c) = 0 at hh
  rw [pair_sub,sub_eq_zero,← expand_letter hn ψ hd,← expand_letter hn ψ hb,
    read_expand hn ψ _ _ _ _ _ C.analytic _ (letter_analytic hd _),
    read_expand hn ψ _ _ _ _ _ C.analytic _ (letter_analytic hb _)] at hh
  exact hh
theorem real_step (hz : ∀ i, constantCoeff (Z i) = 0)
    (Y : E) (hy : normalized ρ S.η Y) (O : Family) (hO : Exterior F u O) (c : A) :
    Slot.pairing S.protect S.region.small S.η O o (F.slice o S.η.width)
      (S.action π₀ S.op.base Y c) =
    Slot.pairing S.protect S.region.small S.η O o (F.slice o S.η.width)
      (update S K Y c) := by
  have he := congrArg (Jet.constant ℂ n)
    (C.reading (U := fun _ => Y) O hO c analyticAt_const (.of_forall fun _ => hy))
  have hc (f : (ι → ℝ) → ℝ) : Jet.constant ℂ n (specialize ψ (formal f)) = (f 0 : ℂ) := by
    change Jet.constant ℂ n (ψ (read Z M (formal f))).val = _
    rw [constant_project hz,residue_read,Magnetic.Germ.constant]
  rw [hc,hc,C.base] at he
  rw [← C.exact_base]
  exact Complex.ofReal_injective he.symm

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
