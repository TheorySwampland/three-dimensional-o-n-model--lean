module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Intact
import Mathlib.Tactic.Ring

/-! Use the intact collar test with all initial radii left in place.
The field-to-row conversion transports to the depleted graph with
the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length Thermal.Length.Weak
open Thermal.Length.Arrival (place place_eq)
open Critical

variable {s d N r t l : ℕ} {c z : Site} {A : Finset ↥(box N)} {K H M : ℝ}
local notation "G" => freeGraph betaChi_pos.le (box N)
local notation "G₁" => identify G (oneRoot A)
local notation "S" => Finset.image some (Weak.left s N)

open NonGaussian.Bridge.Chain.Signed (environment environment_jump)
variable {q : Option ↥(box N) → ℝ}
local notation "D₁" => environment G₁ q

open Current.Twist.Row.Jump (mean)

variable (h : Far s d A c) (r₀ : Ready s q)
include h r₀

theorem row_scale (hz : z ∈ zone s t) :
    mean G₁ q (oneRoot A ∘ place N z) (box (3*t)) none =
      Real.sqrt (q none) *
        (Weak.row D₁ (sample N) none z (3*t) / (box (3*t)).card) := by
  rw [mean,Weak.row,← mul_div_assoc,mul_sum]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (sum_congr rfl fun y hy => ?_)
  have he : (place N z y).val = z+y :=
    place_eq (fun _ hu => Cut.box_subset (by have := h.room; omega : 3*s ≤ N)
      (zone_mem hz hu)) _ hy
  have hh : (place N z y).val ∈ box (3*s) := by rw [he]; exact zone_mem hz hy
  have hp : oneRoot A (place N z y) = sample N (z+y) := by
    rw [h.plain hh]
    simp only [sample,Function.comp_apply,place,zero_add]
  have hx : q (oneRoot A (place N z y)) = 1 := by
    rw [h.plain hh]
    exact r₀.near _ (Cut.box_subset (by omega : 3*s ≤ 4*s) hh)
  rw [Function.comp_apply,response_scale,hx,Real.sqrt_one,mul_one,hp]

theorem reduced_trial (hp : 0 < q none) (u : Remote.Uniform betaChi_pos.le K N l t)
    (ht : 4*(l*t) ≤ s) : Weak.Trial D₁ (position c) (sample N) none S betaChi K s t := by
  intro z hz a ha f hf hu hm
  have hz' := (mem_filter.mp hz).1
  let v := c-z
  have hv : v ∉ box (l*t) := h.avoids hz' (by omega)
  have hb (x : Option ↥(box N)) (hx : x ∈ S) : Remote.optionPos v z x ∉ box (l*t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Remote.zone_small h.positive ht hz (mem_left.mp hy)
  have hg := u.identified A h.many _ _ _
    (Remote.identified_in_box betaChi_pos.le hv hb ⟨c,h.located z hz' (l*t) (by omega)⟩)
    q r₀.nonneg r₀.upper (clear h r₀ (by omega) hz) none hv
  have he (x : Option ↥(box N)) : Remote.optionPos v z x = position c x-z := by
    cases x <;> rfl
  simp only [he] at hg
  rw [row_scale h r₀ hz,mul_left_comm K] at hg
  have hs (x) (hx : x ∈ S) : q x = 1 :=
    full h r₀ (Cut.box_subset (by omega : s ≤ 3*s) (h.reach.inner _ hx))
  have hw (x : Option ↥(box N)) (hx : position c x-z ∈ box (3*t)) : q x = 1 :=
    full h r₀ (by simpa only [add_sub_cancel] using zone_mem hz hx)
  have hx : target (position (N := N) c) z t =
      Source.physical (fun y => position c y-z ∈ box t) := by
    funext i
    cases i <;> rfl
  rw [hx]
  exact field_env hg r₀.nonneg hp hs hw a ha f hf hu hm

theorem on_peak (hp : 0 < q none)
    (ht : ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
      Remote.Uniform betaChi_pos.le K N l (2^i)) (hl : 1 ≤ l) :
    OnPeak D₁ (position c) (sample N) none S betaChi K M (4*l) s := by
  intro i hi hi' hu
  have hx := (Nat.lt_two_pow_self (n := i)).le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 4*l by omega)).trans hi)
  exact reduced_trial h r₀ hp (ht i hx hi' hu) (by rwa [mul_assoc] at hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
