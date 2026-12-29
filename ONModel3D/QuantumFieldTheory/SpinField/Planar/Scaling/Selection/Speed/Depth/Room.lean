module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
import Mathlib.Tactic.Linarith

/-! The depth used for the physical restart fits within both the
available visit and the prescribed time bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter
open Meet (PositiveScale window)
open Meet.Weight (actual)

/-- The available number of mesh steps capped by the time power. -/
def capacity (P : ℕ → Prop) (s₀ ℓ ξ : ℝ) (n : ℕ) : ℝ :=
  min (reach P n : ℝ) ((time s₀ ℓ n) ^ ξ)

variable {w : ℕ → ℝ} {P : ℕ → Prop} {l : Filter ℕ} {s₀ ℓ ξ : ℝ}

private theorem time_nonneg (hℓ : 0 < ℓ) (hl : l ≤ atTop) :
    ∀ᶠ n in l, 0 ≤ time s₀ ℓ n :=
  ((tendsto_time s₀ hℓ).eventually_ge_atTop 0).filter_mono hl

theorem capacity_nonneg (hℓ : 0 < ℓ) (hl : l ≤ atTop) :
    ∀ᶠ n in l, 0 ≤ capacity P s₀ ℓ ξ n :=
  (time_nonneg hℓ hl).mono fun _ hn => le_min (Nat.cast_nonneg _) (Real.rpow_nonneg hn _)

theorem window_capacity (hℓ : 0 < ℓ) (hl : l ≤ atTop)
    (hr : window w =o[l] fun n => (reach P n : ℝ))
    (ht : window w =o[l] fun n => (time s₀ ℓ n) ^ ξ) :
    window w =o[l] capacity P s₀ ℓ ξ := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hr.bound hc, ht.bound hc, time_nonneg hℓ hl] with n hnr hnt hn
  have h₁ : 0 ≤ (reach P n : ℝ) := Nat.cast_nonneg _
  have h₂ : 0 ≤ (time s₀ ℓ n) ^ ξ := Real.rpow_nonneg hn _
  rw [capacity, Real.norm_of_nonneg (le_min h₁ h₂), mul_min_of_nonneg _ _ hc.le]
  exact le_min (by simpa only [Real.norm_of_nonneg h₁] using hnr)
    (by simpa only [Real.norm_of_nonneg h₂] using hnt)

variable (hw : PositiveScale l w) (hℓ : 0 < ℓ) (hl : l ≤ atTop)
    (hr : window w =o[l] fun n => (reach P n : ℝ))
    (ht : window w =o[l] fun n => (time s₀ ℓ n) ^ ξ)

include hw hℓ hl hr ht

theorem actual_lt_capacity {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in l, A * (actual w (capacity P s₀ ℓ ξ) n : ℝ) < capacity P s₀ ℓ ξ n := by
  have hk := capacity_nonneg (P := P) (s₀ := s₀) (ξ := ξ) hℓ hl
  have hoc := window_capacity hℓ hl hr ht
  have hsep := (Meet.Weight.separation hw hk hoc).2.2
  have hden := mul_pos two_pos hA
  filter_upwards [hsep.bound (div_pos one_pos hden), hoc.bound zero_lt_one, hw.large, hk]
    with n hn hc hw' hk'
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hk', div_mul_eq_mul_div,
    one_mul] at hn
  rw [Real.norm_of_nonneg (zero_le_one.trans hw'), Real.norm_of_nonneg hk', one_mul] at hc
  linarith only [(le_div_iff₀ hden).mp hn, hc, hw']

theorem actual_lt_reach : ∀ᶠ n in l, actual w (capacity P s₀ ℓ ξ) n < reach P n := by
  filter_upwards [actual_lt_capacity hw hℓ hl hr ht one_pos] with n hn
  rw [one_mul] at hn
  exact Nat.cast_lt.mp (hn.trans_le (min_le_left _ _))

theorem grid_inside :
    ∀ᶠ n in l, ∀ i, Nat.dist n i ≤ actual w (capacity P s₀ ℓ ξ) n → P i :=
  (actual_lt_reach hw hℓ hl hr ht).mono fun _ hn _ hi => inside (hi.trans_lt hn)

omit hr in
theorem physical_inside {X : Type*} {Y : ℝ → X} {U : Set X}
    (hg : window w =o[l] fun n => (reach (good Y U s₀ ℓ) n : ℝ)) :
    ∀ᶠ n in l, ∀ t : ℝ, |t - time s₀ ℓ n| ≤ ℓ * actual w (capacity (good Y U s₀ ℓ) s₀ ℓ ξ) n →
      Y t ∈ U :=
  (actual_lt_reach hw hℓ hl hg ht).mono fun _ hn _ htime => time_inside hℓ hn htime

omit hw hℓ hl hr ht in
private theorem exponential_error (hw : PositiveScale l w) {K : ℕ → ℝ}
    (hk : ∀ᶠ n in l, 0 ≤ K n) (ho : window w =o[l] K) {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (fun n => Real.exp (-d * K n)) =O[l] fun n => w n ^ m := by
  have hden : 0 < (m : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  apply hw.exponent m
  filter_upwards [ho.bound (div_pos hd hden), hk, hw.large] with n hn hk' hw'
  have hw₀ := zero_le_one.trans hw'
  rw [Real.norm_of_nonneg hw₀, Real.norm_of_nonneg hk', div_mul_eq_mul_div] at hn
  linarith only [(le_div_iff₀ hden).mp hn, hw₀]

theorem capacity_error {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (fun n => Real.exp (-d * capacity P s₀ ℓ ξ n)) =O[l] fun n => w n ^ m :=
  exponential_error hw (capacity_nonneg hℓ hl) (window_capacity hℓ hl hr ht) hd m

theorem actual_error {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (fun n => Real.exp (-d * (actual w (capacity P s₀ ℓ ξ) n : ℝ))) =O[l] fun n => w n ^ m := by
  obtain ⟨h₁, h₂, _⟩ := Meet.Weight.separation hw (capacity_nonneg hℓ hl) (window_capacity hℓ hl hr ht)
  exact exponential_error hw (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (h₁.trans h₂) hd m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
