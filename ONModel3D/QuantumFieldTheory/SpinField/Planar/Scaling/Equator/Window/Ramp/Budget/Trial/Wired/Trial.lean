module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Far

/-! The same peak test works for a whole face patch. Its
contracted vertex is assigned the position of the patch center
in every translated experiment in the collar. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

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

open Current.Twist.Row.Jump (mean)

namespace Far
variable (h : Far s d A c)
include h

theorem trial (u : Remote.Uniform betaChi_pos.le K N l t) (ht : 4*(l*t) ≤ s) :
    Weak.Trial G₁ (position c) (sample N) none S betaChi K s t := by
  apply trial_of_field
  intro z hz
  have hz' := (mem_filter.mp hz).1
  have hs : l*t ≤ s := by omega
  have hc : Linear.Clear (1 : ↥(box N) → ℝ) z (l*t) :=
    ⟨zero_le_one,le_rfl,fun _ hv => Cut.box_subset h.room (Remote.zone_add hs hz hv),
      fun _ _ => rfl⟩
  let v := c-z
  have hv : v ∉ box (l*t) := h.avoids hz' (by omega)
  have ha (x : Option ↥(box N)) (hx : x ∈ S) : Remote.optionPos v z x ∉ box (l*t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Remote.zone_small h.positive ht hz (mem_left.mp hy)
  have hg := u.identified A h.many _ _ _
    (Remote.identified_in_box betaChi_pos.le hv ha ⟨c,h.located z hz' (l*t) (by omega)⟩)
    1 zero_le_one le_rfl hc none hv
  have hp (y : Site) (hy : y ∈ box (3*t)) :
      oneRoot A (place N z y) = sample N (z+y) := by
    have he : (place N z y).val = z+y :=
      place_eq (fun _ hu => Cut.box_subset (by have := h.room; omega : 3*s ≤ N)
        (zone_mem hz hu)) _ hy
    have hh : (place N z y).val ∈ box (3*s) := by rw [he]; exact zone_mem hz hy
    rw [h.plain hh]
    simp only [sample,Function.comp_apply,place,zero_add]
  have hm : mean G₁ 1 (oneRoot A ∘ place N z) (box (3*t)) none =
      Weak.row G₁ (sample N) none z (3*t) / (box (3*t)).card := by
    rw [mean,Weak.row]
    refine congrArg (· / ((box (3*t)).card:ℝ)) (sum_congr rfl fun u hmem => ?_)
    exact congrArg (response G₁ 1 none) (hp _ hmem)
  have he (x : Option ↥(box N)) : Remote.optionPos v z x = position c x-z := by
    cases x <;> rfl
  rw [hm] at hg
  simpa only [he] using hg

theorem peak (ht : ∀ i ≤ s, Peak betaChi i → M < quotient betaChi (2^i) →
    Remote.Uniform betaChi_pos.le K N l (2^i)) (hl : 1 ≤ l) :
    OnPeak G₁ (position c) (sample N) none S betaChi K M (4*l) s := by
  intro i hi hp hu
  have hx := (Nat.lt_two_pow_self (n := i)).le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 4*l by omega)).trans hi)
  exact h.trial (ht i hx hp hu) (by rwa [mul_assoc] at hi)

end Far
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
