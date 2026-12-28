module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Traits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Price

/-! The surviving field path at one selected entrance. All
costs on the right are measured on the erased graph at the same
entrance. The source test is used only at the smaller radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (slidingConstant)
open Critical.Drop (axial)
open Arrival (place)
open NonGaussian.Bridge (freeGraph response response_mono)
open Weak (ghost level target erase reach)
open Weak.Choose (At)
open Weak.Lower (portion cutoff)
open Weak.Loss (damage)
open Current.Twist.Row.Jump (tile tile_subset TwoLabel mean chargeLoss gain_erased)

variable {I : Type} [Fintype I] [DecidableEq I] {β : Band} {h c f ξ K H : ℝ}
    {w z : Site} {s t N l L B M : ℕ} {π : ↥(box N) → I} {p : I → Site}
    {q r : Option I → ℝ}

theorem Scale.gain (a : Scale L B M) (hL : 6 ≤ L) (hl : l < L) (ht : 1 ≤ t)
    (hs : M*t ≤ s) (hz : z ∈ box (2*s)) (hi : Inner β c t) (hc : 0 < c)
    (he : 12 * axial (XY.freeState β) (L*t) ≤ c/2 * level β t ^ 2)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8) (hH : 0 ≤ H)
    (hn : 2 * ((L:ℝ)+3)^2 * slidingConstant * X β t ≤ portion B/8 * X β s)
    (hclear : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (S : Finset I) (hh : 0 ≤ h) (hq : 0 ≤ q) (hv : 0 < q none) (hQ : q ≤ 1)
    (hf : 0 < f) (hf' : f ≤ level β s * Real.sqrt (q none)) (y : I) :
    let G := Ring.identify (freeGraph (in_band β.property).1.le (box N)) π
    let P := π ∘ place N w
    let W := ghost G S hh
    Frame G π S p w (4*s) → Test G π S β K l t →
    (∀ u ∈ box (3*s), ∀ v ∈ box (3*s),
      response G (q ∘ some) (P u) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-u)) →
    (∀ u, p u ∈ box (3*s) → response W q (some u) none ≤ f) →
    At W (erase*q) none (target p z (L*t)) (some y) r →
    damage W q (box (3*s)) (some ∘ P) (Function.update r none (q none)) ≤
      cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
    TwoLabel W r (some ∘ P) (some y) (tile t z) β ξ H z s L t →
    ((reach W (Function.update r none (q none)) (some y) none (target p z t)).toReal *
      level β s^2)^2 ≤ Current.Twist.Row.Jump.multiplier (portion B) (factor c) ξ H * (K*f)^2 *
      mean W r (some ∘ P) (box (3*s)) (some y) *
      chargeLoss W r (some ∘ P) β s t (tile t z) (some y) := by
  intro G P W hp htest hfull hcap ha hd hlabel
  have hb := in_band β.property
  have ht' : 6*t ≤ s :=
    (Nat.mul_le_mul_right _ (a.six.trans a.room)).trans hs
  have hl' : L*t ≤ s := (Nat.mul_le_mul_right _ ((Nat.le_add_right _ 3).trans a.shift)).trans hs
  have hm := a.traits hL ht hs hz hi hc he hp.position hclear S hh hq hv hf.le hf' y hfull
    (fun x hx => hcap _ (by change p (π (place N w x)) ∈ box (3*s); rw [subset_position hp.position hclear hx]; exact hx)) ha hd
  have htst := htest.field ht hl hl' hz hp (fun x => hQ (some x)) hclear ha
  have hr : r none = 0 := by
    rw [ha.clean,Pi.mul_apply,show erase (none : Option I) = 0 from rfl,zero_mul]
  have h₀ := Weak.Lower.portion_pos (show 1 ≤ B from (by decide : 1 ≤ 6).trans a.six)
  have htgt : target p z t = Source.physical (fun i => p i-z ∈ box t) := by
    funext i
    cases i <;> rfl
  rw [update,htgt]
  refine gain_erased (S := S) G P hb ha.entered.nonnegative ht ht' hL h₀ (factor_pos hc) hH hz hξ hu
    hn hh hr hm hlabel htst hv (hQ none) hf ?_ ?_
  · have hB : slidingConstant ≤ B := by
      refine le_trans ?_ a.paid
      unfold Weak.Lower.expense
      have hu := Critical.slidingConstant_pos
      have hv := Critical.pointDecayConstant_pos
      nlinarith only [hu,mul_pos hu hv]
    have hs' : slidingConstant * t ≤ s :=
      (mul_le_mul_of_nonneg_right (hB.trans (Nat.cast_le.mpr a.room)) (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hs)
    have hv' : level β s ≤ level β t := by
      simpa using Weak.level_slide (H := 1) hb ht (a.radius ht hs).2 (by simpa using hs')
    exact hf'.trans (mul_le_mul_of_nonneg_right hv' (Real.sqrt_nonneg _))
  · intro x hx
    have hsub := tile_subset ht' hz (Current.Twist.Row.Jump.mem_tile.mpr hx)
    exact (response_mono W (restore hq ha).2.1 _ _).trans (hcap x hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
