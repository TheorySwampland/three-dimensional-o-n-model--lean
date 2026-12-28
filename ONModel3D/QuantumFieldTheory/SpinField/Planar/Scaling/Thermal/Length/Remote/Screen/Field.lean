module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress

/-! Use the small-radius test at the first physical approach.
Restoring the field clock costs nothing, because the approach
precedes every stay at that vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Bridge
open Weak (erase ghost target reach level level_pos)
open Weak.Choose (At)
open Current.Twist.Row.Jump (mean tile tile_card tile_subset mem_tile erase_response)
open Arrival (place)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {S : Finset I}
    {N s t L l : ℕ} {π : ↥(box N) → I} {p : I → Site} {w z : Site}
    {q r : Option I → ℝ} {h β K f : ℝ} {hh : 0 ≤ h}

theorem suffix (htest : Test G π S β K l t)
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hl : l < L) (hL : 6 ≤ L) (hs : L*t ≤ s) (hz : z ∈ box (2*s))
    (hp : Frame G π S p w (4*s)) (hq : 0 ≤ q) (hQ : q ≤ 1) (hu : 0 < q none)
    (hc : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (hf : 0 < f) (hf' : f ≤ level β t * Real.sqrt (q none))
    (hcap : ∀ i, p i ∈ box (3*s) → response (ghost G S hh) q (some i) none ≤ f)
    (j : Option I) (ha : At (ghost G S hh) (erase*q) none (target p z (L*t)) j r) :
    reach (ghost G S hh) (Function.update r none (q none)) j none (target p z t) ≤
      ENNReal.ofReal (K*f / (level β t ^ 2 * (box (3*t)).card)) *
      ∑ i ∈ tile t z, ENNReal.ofReal (response (ghost G S hh) r j (some (π (place N w i)))) := by
  cases j with
  | none => exact False.elim ha.entered.inside
  | some y =>
    have hr := restore hq ha
    have hr₀ : r none = 0 := by
      rw [ha.clean,Pi.mul_apply,show erase (none : Option I) = 0 from rfl,zero_mul]
    have he := htest.field ht hl hs hz hp (fun i => hQ (some i)) hc ha
      h hh _ hu (hQ none) f hf hf' (fun x hx => (response_mono _ hr.2.1 _ _).trans
        (hcap x (tile_subset ((Nat.mul_le_mul_right t hL).trans hs) hz (mem_tile.mpr hx))))
    have hp' := level_pos hb ht
    have h₀ : 0 < ((box (3*t)).card:ℝ) := by rw [Pressure.box_card]; positivity
    have hT : target p z t = Source.physical (fun i => p i-z ∈ box t) := by
      funext i
      cases i <;> rfl
    rw [update,hT]
    simp only [erase_response G S hh hr₀]
    rw [← ENNReal.ofReal_toReal (Weak.reach_finite _ hr.1),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..),
      ← ENNReal.ofReal_mul (show 0 ≤ K*f / (level β t^2 * (box (3*t)).card) by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mean,tile_card] at he
    refine (le_div_iff₀ (sq_pos_of_pos hp')).mpr he |>.trans_eq ?_
    simp only [Function.comp_apply]
    field_simp

theorem Plan.pay (a : Plan p s t L) (htest : Test G π S β K l t)
    (hb : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hl : l < L) (hL : 6 ≤ L) (hs : L*t ≤ s)
    (hp : Frame G π S p w (4*s)) (hq : 0 ≤ q) (hQ : q ≤ 1) (hu : 0 < q none)
    (hc : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (hf : 0 < f) (hf' : f ≤ level β t * Real.sqrt (q none))
    (hcap : ∀ i, p i ∈ box (3*s) → response (ghost G S hh) q (some i) none ≤ f)
    (x : I) (hx : p x ∉ box (3*s)) {A : ℝ≥0∞}
    (ha : a.Supply (ghost G S hh) q x A) :
    A * reach (ghost G S hh) q (some x) none (target p 0 s) ≤
      ENNReal.ofReal (K*f / level β t ^ 2) * a.expense (ghost G S hh) q x (π ∘ place N w) := by
  let Y (i : Site) := tested (ghost G S hh) (erase*q) (some x) (some (π (place N w i)))
    (a.ordinary i)
  let C := ENNReal.ofReal (K*f / (level β t ^ 2 * (box (3*t)).card))
  have ht' : 6*t ≤ s := (Nat.mul_le_mul_right _ hL).trans hs
  have he (z : Site) (hz : z ∈ box (2*s)) :
      tested (ghost G S hh) q (some x) none
        (fun w => a.field z w * Weak.priorMark none (target p z t) w) ≤
        C * ∑ i ∈ tile t z, Y i := by
    have h₁ : ¬ target p z (L*t) (some x) := by
      intro hm
      apply hx
      refine Critical.mem_box_norm.mpr ((norm_le_norm_sub_add (p x) z).trans ?_)
      exact (add_le_add (Critical.mem_box_norm.mp (show p x-z ∈ box (L*t) from hm))
        (Critical.mem_box_norm.mp hz)).trans (by exact_mod_cast (show L*t+2*s ≤ 3*s by omega))
    have h₂ : ∀ j, target p z t j → target p z (L*t) j := by
      rintro (_|j) hj
      · exact False.elim hj
      exact Critical.Cut.box_subset (Nat.le_mul_of_pos_left t (show 1 ≤ L by omega)) hj
    have h₃ : ∀ j : Option I, j ≠ none → Weak.erase j = 1 := by
      rintro (_|j) hj
      · exact (hj rfl).elim
      rfl
    exact transfer (ghost G S hh) hq Weak.erase_nonneg Weak.erase_le h₃ h₁ h₂
      (tile t z) (some ∘ π ∘ place N w) C (a.before z hz) (a.after z hz)
      (fun j _ hj => suffix htest hb ht hK hl hL hs hz hp hq hQ hu hc hf hf' hcap j hj)
  refine (a.supply _ _ _ ha).trans ((Finset.sum_le_sum he).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (multiplicity ht' Y) C).trans_eq ?_
  have h₀ : 0 < ((box (3*t)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hc' : C * (box (3*t)).card = ENNReal.ofReal (K*f / level β t ^ 2) := by
    unfold C
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul'
      (Nat.cast_nonneg (α := ℝ) (box (3*t)).card)]
    have hleb := level_pos hb ht
    exact congrArg ENNReal.ofReal (by field_simp)
  rw [← mul_assoc,hc']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
