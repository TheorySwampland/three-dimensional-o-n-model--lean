module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Traits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Clock

/-! Construct the local readings under the actual first-approach
measure. Only the estimate for two labels is needed at those
entrances which pass the loss test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Arrival (place)
open NonGaussian.Bridge (freeGraph response response_mono)
open Weak (ghost level target erase)
open Weak.Choose (At)
open Weak.Lower (portion)
open Current.Twist.Row.Jump (tile tile_subset TwoLabel Tested observed threshold full)

variable {I : Type} [Fintype I] [DecidableEq I] {β : Band} {h c f ξ K H : ℝ}
    {w : Site} {s t N l L B M : ℕ} {π : ↥(box N) → I} {p : I → Site}
    {q : Option I → ℝ}

theorem Scale.tested (a : Scale L B M) (hL : 6 ≤ L) (hl : l < L) (ht : 1 ≤ t)
    (hs : M*t ≤ s) (hi : Inner β c t) (hc : 0 < c)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hclear : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (S : Finset I) (hh : 0 ≤ h) (hq : 0 ≤ q) (hv : 0 < q none) (hQ : q ∘ some ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none)) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    let W := ghost G S hh
    let d := observed G S hh P q s
    let ε := threshold β (portion B) s t
    Frame G π S p w (4*s) → Test G π S β K l t → full G (q ∘ some) P β s →
    (∀ u ∈ box (3*s), response W q (some (P u)) none ≤ f) →
    (∀ z ∈ box (2*s), ∀ y r, At W (erase*q) none (target p z (L*t)) (some y) r →
      d (Function.update r none (q none)) ≤ ε →
      TwoLabel W r (some ∘ P) (some y) (tile t z) β ξ H z s L t) →
    Tested G S hh P p q β (portion B) (factor c) ξ H K f s t L d ε := by
  intro G P W d ε hp htest hfull hcap hlabel z hz y r ha hd
  have ht' : 6*t ≤ s := (Nat.mul_le_mul_right _ (a.six.trans a.room)).trans hs
  have hl' : L*t ≤ s := (Nat.mul_le_mul_right _ ((Nat.le_add_right _ 3).trans a.shift)).trans hs
  refine ⟨a.traits hL ht hs hz hi hc he hp.position hclear S hh hq hv hf hf' y hfull hcap ha hd,
    hlabel z hz y r ha hd,htest.field ht hl hl' hz hp hQ hclear ha,?_⟩
  intro x hx
  have hsub := tile_subset ht' hz (Current.Twist.Row.Jump.mem_tile.mpr hx)
  have hv := hp.recover x (Critical.Cut.box_subset (show 3*s ≤ 4*s by omega) hsub)
  have hu := hcap _ hsub
  change response W q (some (π (place N w (p x)))) none ≤ f at hu
  rw [hv] at hu
  exact (response_mono W (restore hq ha).2.1 _ _).trans hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
