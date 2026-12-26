module

public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Test
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Change
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Direct
public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Phase
import Mathlib.Tactic

/-! Both normalized squares and mixed observations after rotating and translating the second layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe

open Filter MeasureTheory
open Mehler (Label)
open Restriction (H)
open Direction (column north)
open Truncation (Space amplitude tail shifted)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {β ρ A : ℝ} {r R : ℕ}

variable {L : ℕ → ℕ+} {u : ℕ → GroupO N}
  {y : ∀ n, Square (L n)} {x : Rotor.Field N} {g : H N} {τ : Momentum → ℂ}

theorem transformed (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (h : Weak N β ρ A r R) (hL : Tendsto L atTop Shape.widths) (hu : Tendsto u atTop (𝓝 g.val))
    (hx : Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
      atTop (𝓝 (Chart.pack (x,0))))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k)))
    (f : Space N S →ᵇ ℝ) :
    Tendsto (fun n => ∫ z, f (Reading.X S A z) *
      (Affinity.U N (L n) β r (z.1, Copy.combined (u n) (y n) z.2) *
       Affinity.U N (L n) β R (z.1, Copy.combined (u n) (y n) z.2))
        ∂Facing.reference N (L n) β) atTop
      (𝓝 (tail N S r R * ∫ p, f p *
        (amplitude ρ r (shifted g x τ p) * amplitude ρ R (shifted g x τ p))
        ∂Truncation.reference N S)) := by
  simp only [physical hN, ← limiting ρ r R g x (Compact.phase hτ).2.2 f]
  exact test hβ hρ hr hR h hL hu hx hτ f

theorem turned (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (h : Weak N β ρ A r R) (h' : Weak N β ρ A R R)
    (hL : Tendsto L atTop Shape.widths) (hu : Tendsto u atTop (𝓝 g.val))
    (hx : Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
      atTop (𝓝 (Chart.pack (x,0))))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k)))
    (S : Finset Label) :
    Hellinger.Read (fun n => Facing.reference N (L n) β)
      (fun _ => Reading.X S A)
      (fun n z => Affinity.U N (L n) β r (z.1, Copy.combined (u n) (y n) z.2))
      (fun n z => Affinity.U N (L n) β R (z.1, Copy.combined (u n) (y n) z.2))
      (Truncation.reference N S) (amplitude ρ r ∘ shifted g x τ) (amplitude ρ R ∘ shifted g x τ)
      (tail N S r R) := by
  refine ⟨?_, fun f => ?_, transformed hN hβ hρ hr hR h hL hu hx hτ⟩
  · filter_upwards [hL.eventually Shape.even] with n hn
    have hc := (Unitary.act (u n) (y n)).continuous
    exact ⟨((Affinity.U N (L n) β r).continuous.comp hc).measurable,
      ((Affinity.U N (L n) β R).continuous.comp hc).measurable,
      unit hβ hn hr _ _, unit hβ hn hR _ _⟩
  · simpa only [Function.comp_apply, sq, Truncation.tail_self N S hR, one_mul] using
      transformed hN hβ hρ hR hR h' hL hu hx hτ f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Observe
end
