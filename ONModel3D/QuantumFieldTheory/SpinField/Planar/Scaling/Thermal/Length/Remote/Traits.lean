module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress

/-! The row inputs at an actual entrance of the erased graph,
with the stopping test evaluated on its restored field table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Arrival (cube place)
open NonGaussian.Bridge (freeGraph response response_mono)
open Weak (ghost level target erase)
open Weak.Choose (At)
open Weak.Lower (portion cutoff)
open Weak.Loss (damage)
open Current.Twist.Row.Jump (tile tile_size tile_card mem_tile Traits)

variable {I : Type} [Fintype I] [DecidableEq I] {β : Band} {h c f : ℝ}
    {w z : Site} {s t N L B M : ℕ} {π : ↥(box N) → I} {p : I → Site}
    {q r : Option I → ℝ}

theorem Scale.traits (a : Scale L B M) (hL : 6 ≤ L) (ht : 1 ≤ t)
    (hs : M*t ≤ s) (hz : z ∈ box (2*s)) (hi : Inner β c t) (hc : 0 < c)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hp : ∀ x, cube w (4*s) x → p (π x) = x.val - w)
    (hclear : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (S : Finset I) (hh : 0 ≤ h) (hq : 0 ≤ q) (hv : 0 < q none)
    (hf : 0 ≤ f) (hf' : f ≤ level β s * Real.sqrt (q none)) (y : I) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    (∀ u ∈ box (3*s), ∀ v ∈ box (3*s),
      response G (q ∘ some) (P u) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-u)) →
    (∀ u ∈ box (3*s), response (ghost G S hh) q (some (P u)) none ≤ f) →
    At (ghost G S hh) (erase*q) none (target p z (L*t)) (some y) r →
    damage (ghost G S hh) q (box (3*s)) (some ∘ P) (Function.update r none (q none)) ≤
      cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
    Traits G P (r ∘ some) β (portion B) (factor c) (tile t z) s t y := by
  intro G P hu hcap ha hl
  have hd : ∀ x ∈ tile t z, x-z ∈ box (3*t) := fun _ hm => mem_tile.mp hm
  have hD : (t:ℝ)^3 ≤ (tile t z).card := by rw [tile_card]; exact (tile_size ht).1
  have hlt : L*t ≤ s := (Nat.mul_le_mul_right t
    ((Nat.le_add_right L 3).trans a.shift)).trans hs
  have hr := at_clear hp hclear hlt hz ha
  obtain ⟨hr₁,hr₂,hr₃⟩ := restore hq ha
  have hr' : r ∘ some ≤ q ∘ some := fun u => hr₂ (some u)
  rw [update] at hl
  have hready : Ready G (r ∘ some) P β B s t (tile t z) :=
    (a.field (in_band β.property) ht hs hz hd hD π S hh hq hv hr₁ hr₂ hr₃ hf hf' hclear
      (fun u h₁ v h₂ => (response_mono G hr' (P u) (P v)).trans (hu u h₁ v h₂)) hcap hl).2
  refine ⟨hready.bound,fun u hm => hready.upper u (hready.inside hm),
    hready.mean_lower (in_band β.property) ht hc hd (subset_injective hp hclear hready.inside)
      ?_ ?_ y⟩
  · exact fun x hx => (coordinates (by omega) hr (hd x hx)).2.2
  · exact fun x hx v hu => hi.pair hL he hr (hd x hx) (hd v hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
