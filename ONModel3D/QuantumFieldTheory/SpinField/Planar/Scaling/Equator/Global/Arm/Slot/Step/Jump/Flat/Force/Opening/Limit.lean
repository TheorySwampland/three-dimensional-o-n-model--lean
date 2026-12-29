module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Shape
import Mathlib.Tactic.Linarith

/-! # Opening charge in the limiting magnetic entropy

The tests involving a growing exterior are estimated before the limit.
Only the fixed pieces of the window and the two remote observations
are evaluated in the limiting strip entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {d : ℝ}

def loss (S : Finset Sweep.Site → ℝ) (W E P : Finset Sweep.Site) :=
  S W - S (W \ E) + (S (W \ E ∪ P) - S (W ∪ P))

theorem sample (h : Box S Λ R) {W X V K J B T E : Finset Sweep.Site}
    (hk : K ⊆ W) (hj : J ⊆ W) (hd : Disjoint K J)
    (hx : Disjoint X W) (hv : Disjoint V W) (ha : Disjoint (X ∪ K) (V ∪ J))
    (he : E ⊆ W) (hb : Disjoint B T) (hy : B ∪ T ⊆ W) (he' : Disjoint E (B ∪ T))
    (hw : W \ (B ∪ T) = K ∪ J)
    (hc : cmi S (X ∪ K) ∅ (V ∪ J) ≤ d)
    (ht : ∀ᶠ n in atTop,
      info (R n) E B (((W ∪ (X ∪ V)) \ E) \ (B ∪ T)) ≤ d ∧ info (R n) E T (Λ n \ W) ≤ d) :
    cmi S X W V ≤ d + loss S W E (X ∪ V) + (d + d) := by
  have hl := Finite.slit h.submod h.empty hk hj hd ha hx hv
  have hm : S W - S (K ∪ J) + (S (K ∪ J ∪ (X ∪ V)) - S (W ∪ (X ∪ V))) ≤
      loss S W E (X ∪ V) + (d + d) := by
    unfold loss
    refine le_of_tendsto_of_tendsto (((h.read _).sub (h.read _)).add
      ((h.read _).sub (h.read _))) ((((h.read _).sub (h.read _)).add
        ((h.read _).sub (h.read _))).add_const _) ?_
    filter_upwards [h.finite,h.grow.eventually_ge_atTop (W ∪ (X ∪ V)),ht] with n hn hu hi
    have hh := Finite.prior hn hu (Finset.disjoint_union_right.mpr ⟨hx.symm,hv.symm⟩)
      he hb hy he'
    rw [hw] at hh
    exact hh.trans (add_le_add le_rfl (add_le_add hi.1 hi.2))
  linarith only [hl,hc,hm]

open Slot (charge)

theorem average_cost (S : Finset Sweep.Site → ℝ) {W E P : Set ℂ}
    (hw : Sweep.Window W) (he : Sweep.Window E) (hp : Sweep.Window P) :
    Integrable (fun ω => loss S (sites ω W) (sites ω E) (sites ω P)) law ∧
      (∫ ω, loss S (sites ω W) (sites ω E) (sites ω P) ∂law) = cost S W E P := by
  have h₁ := integrable_sites S hw
  have h₂ := integrable_sites S (hw.sdiff he)
  have h₃ := integrable_sites S ((hw.sdiff he).union hp)
  have h₄ := integrable_sites S (hw.union hp)
  simp only [loss,← sites_sdiff hw.bounded he.bounded,
    ← sites_union (hw.sdiff he).bounded hp.bounded,← sites_union hw.bounded hp.bounded]
  refine ⟨(h₁.sub h₂).add (h₃.sub h₄),?_⟩
  unfold cost Sweep.average
  exact (integral_add' (h₁.sub h₂) (h₃.sub h₄)).trans
    (congrArg₂ (· + ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄))

theorem average_bound {W X V E : Set ℂ}
    (hw : Sweep.Window W) (hx : Sweep.Window X) (hv : Sweep.Window V)
    (he : Sweep.Window E)
    (ht : ∀ᵐ ω ∂law, cmi S (sites ω X) (sites ω W) (sites ω V) ≤
      d + loss S (sites ω W) (sites ω E) (sites ω (X ∪ V)) + (d + d)) :
    charge S X W V ≤ d + cost S W E (X ∪ V) + (d + d) := by
  obtain ⟨hi,heq⟩ := average_cost S hw he (hx.union hv)
  have hi' : Integrable (fun ω => cmi S (sites ω X) (sites ω W) (sites ω V)) law := by
    have h₁ := integrable_sites S (hx.union hw)
    have h₂ := integrable_sites S (hw.union hv)
    have h₃ := integrable_sites S hw
    have h₄ := integrable_sites S ((hx.union hw).union hv)
    simp only [cmi,← sites_union hx.bounded hw.bounded,← sites_union hw.bounded hv.bounded,
      ← sites_union (hx.union hw).bounded hv.bounded]
    exact ((h₁.add h₂).sub h₃).sub h₄
  rw [charge,← heq]
  have h₀ := (integrable_const (μ := law) d).add hi
  refine (integral_mono_ae hi' (h₀.add (integrable_const (d+d))) ht).trans_eq ?_
  rw [integral_add' h₀ (integrable_const _),integral_add' (integrable_const _) hi]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening
end
