module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Atom

/-! Extend the equality to normal measures in both colors and all jet coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Physical

open Network Network.Flow
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass point Room scale)
open Initial (Tested)
open Initial.Window (shrink reduced shrink_point shrink_tested)
open Magnetic.Germ (sample specialize formal)
open Finset MvPowerSeries
open scoped Classical Topology

variable {κ ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame κ} {u γ Δ : ℝ} {n M k : ℕ} {η : Wide}
    {Z : ι → MvPowerSeries ι ℝ} {o : F.Tables}
    {x : (ι → ℝ) → Table.Map F.Tone}

local notation "W" => Mass F u
local notation "E" => (Fin 2 → W)
local notation "B" => (ι → ℝ)

variable (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {a b : (ι → ℝ) → (Fin 2 → Mass F u) →L[ℝ] ℝ}

set_option maxHeartbeats 1100000 in
include hn in
theorem extend_two (η : Wide) (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (ht : ∀ z j, Tested (fun w : W => a z (Pi.single j w)))
    (hu : ∀ z j, Tested (fun w : W => b z (Pi.single j w)))
    (he : ∀ j (w : Slot.Local F u),
      specialize ψ (formal (fun z => a z (Pi.single j (point η w)))) =
      specialize ψ (formal (fun z => b z (Pi.single j (point η w))))) (Y : E) :
    specialize ψ (formal (fun z => a z Y)) =
      specialize ψ (formal (fun z => b z Y)) := by
  have hs (j : Fin 2) (w : W) :
      specialize ψ (formal (fun z => a z (Pi.single j w))) =
        specialize ψ (formal (fun z => b z (Pi.single j w))) := by
    let L := ContinuousLinearMap.single ℝ (fun _ : Fin 2 => W) j
    have h₁ := Slot.analytic_comp ha (analyticAt_const (v := L))
    have h₂ := Slot.analytic_comp hb (analyticAt_const (v := L))
    let hpair := pair_ext (S := tests F u) (x := fun _ => w) hn ψ (tests_closed F u) (point η) (points F u η) h₁ h₂
      (.of_forall fun z => ht z j) (.of_forall fun z => hu z j) (he j)
      (analyticAt_const (v := w))
    exact hpair
  have hY : ∑ j, Pi.single j (Y j) = Y := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h₁ (j) := analytic_apply ha (analyticAt_const (v := Pi.single j (Y j)))
  have h₂ (j) := analytic_apply hb (analyticAt_const (v := Pi.single j (Y j)))
  have hsum (p : B → E →L[ℝ] ℝ) : (fun z => p z Y) =
      fun z => ∑ j, p z (Pi.single j (Y j)) := by
    funext z
    rw [← map_sum,hY]
  rw [hsum a,hsum b,Magnetic.Germ.formal_sum h₁,Magnetic.Germ.formal_sum h₂,map_sum,map_sum]
  exact sum_congr rfl fun j _ => hs j _

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {h : Room F u η γ} {p : Slot.Placement F u} {c : Fin 2} {d : ℕ} {O : Family}
    (s : Slot.SpectralWindow o η Δ γ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)

include s hx hx₀ hn

theorem Samples.fixed (hs : Samples h p o x Z M k O c d)
    (Y : E) (hy : Mark.Orbit.project Y = Y) :
    specialize ψ (formal (fun z => Mark.observe h o x O z (shrink h d (Y c)))) =
      specialize ψ (formal (fun z => Mark.observe h o x O z
        (h.replacement p o k d c (x z) Y))) := by
  have ho : AnalyticAt ℝ (Mark.observe h o x O) 0 :=
    (Slot.pairing_analytic h.fit.one h.upper η O o _).comp hx
  have hr := (h.replacement_analytic p o s k d c).comp_of_eq hx hx₀
  let L : E →L[ℝ] W := (shrink h d).comp ((ContinuousLinearMap.proj c).comp Mark.Orbit.project)
  let A := fun z => (Mark.observe h o x O z).comp L
  let D := fun z => (Mark.observe h o x O z).comp ((h.replacement p o k d c (x z)).comp Mark.Orbit.project)
  have ha : AnalyticAt ℝ A 0 := Slot.analytic_comp ho analyticAt_const
  have hb : AnalyticAt ℝ D 0 := Slot.analytic_comp ho (Slot.analytic_comp hr analyticAt_const)
  rw [← hy]
  refine extend_two hn ψ η ha hb (fun z j => ?_) (fun z j => ?_) (hs.on_point h p hn ψ) Y
  · obtain ⟨V,hV⟩ := shrink_tested h d (Slot.readAt h.fit.one h.upper η O o (x z))
    obtain ⟨P,hP⟩ := Initial.Normal.projected j c V
    exact ⟨P,fun M => (hV _).trans (hP M)⟩
  exact Initial.Normal.replacement h p o (x z) (fun M => Mark.Orbit.project (Pi.single j M))
    (Initial.Normal.projected j) k d c (Slot.readAt h.fit.one h.upper η O o (x z))

theorem Samples.extend (hs : Samples h p o x Z M k O c d)
    (Y : Values n E) (hy : ∀ j, Mark.Orbit.project (Y j) = Y j) :
    pair (exteriorRead hn ψ h.fit.one h.upper η o x O) (fun j => shrink h d (Y j c)) =
      pair (exteriorRead hn ψ h.fit.one h.upper η o x O)
        (apply (expand hn ψ (h.replacement p o k d c ∘ x)) Y) := by
  have ho := (Slot.pairing_analytic h.fit.one h.upper η O o _).comp hx
  have hr := (h.replacement_analytic p o s k d c).comp_of_eq hx hx₀
  rw [exteriorRead,Full.probe_apply hn ψ ho hr,pair_sum]
  refine sum_congr rfl fun j _ => congrArg (· * basis n j) ?_
  rw [test_expand hn ψ ho]
  exact hs.fixed hn ψ s hx hx₀ (Y j) (hy j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Physical
end
