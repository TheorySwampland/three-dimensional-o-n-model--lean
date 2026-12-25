module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Response

/-! Two far legs from the defects of one smooth source and its translates: `TwoLeg` follows
from `Quiet`, which only speaks about translates of one inner source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Combine (IsShell)
open Chain (sample sample_apply sample_support)
open Ratio (defect)
open Ratio.Far (seed)
open Ratio.Trace (slide)
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- At the end of a still interval the bounded windows of a shell have small defects against
all translates of the smooth source over a box of the inner scale. -/
def Quiet (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (a b C : ℝ), 0 < a → ∀ (A : ℕ) (K : ℝ), 0 < K → ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀,
    ∀ n ≥ m + M, Combine.Still i j ν κ m n → ∀ h, IsShell i j ν a b C (2 ^ n) h →
      ∀ y ∈ box (A * 2 ^ m), defect i j ν (slide y (seed (2 ^ m / 1000))) h h ≤ K

/-- The response of a shell window at the sites of a much smaller box. -/
theorem shell_response (ht : IsTranslationInvariant ν) {a b C η δ : ℝ} {R : ℕ} {h : Window}
    (hh : IsShell i j ν a b C R h) {x : Site} (hx : ‖point R x‖ ≤ δ)
    (hs : ∀ x y : Site, ‖point R x‖ ≤ δ → a ≤ ‖point R y‖ → ‖point R y‖ ≤ b →
      |charge i j 1 ν (y - x) - charge i j 1 ν y| ≤ η * charge i j 1 ν y) :
    |two i j ν (unit x) h - 1| ≤ η := by
  have he (x : Site) : two i j ν (unit x) h = ∑ y ∈ h.support, h y * charge i j 1 ν (y - x) := by
    rw [Ratio.two_sum ht, unit, Finsupp.support_single _ one_ne_zero, sum_singleton]
    exact sum_congr rfl fun y _ => by rw [Finsupp.single_eq_same, one_mul]
  have h1 := hh.unit
  rw [he] at h1
  simp only [sub_zero] at h1
  rw [he x, ← h1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y ∈ h.support, η * (h y * charge i j 1 ν y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨h2, h3⟩ := hh.support y (Finsupp.mem_support_iff.mp hy)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hh.nonneg y)]
        refine (mul_le_mul_of_nonneg_left (hs x y hx h2 h3) (hh.nonneg y)).trans_eq ?_
        ring
    _ = η := by rw [← mul_sum, h1, mul_one]

/-- The response of an inner window is its total weight. -/
theorem sum_response (ht : IsTranslationInvariant ν) {f h : Window} {B : Finset Site}
    (hB : f.support ⊆ B) {η W : ℝ} (hη : 0 ≤ η) (hW : ∑ x ∈ B, |f x| ≤ W)
    (hr : ∀ x ∈ B, |two i j ν (unit x) h - 1| ≤ η) :
    |two i j ν f h - ∑ x ∈ B, f x| ≤ η * W := by
  have he : two i j ν f h = ∑ x ∈ B, f x * two i j ν (unit x) h := by
    rw [Ratio.two_sum ht]
    refine (sum_congr rfl fun x _ => ?_).trans (sum_subset hB fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul])
    rw [Ratio.two_sum ht, unit, Finsupp.support_single _ one_ne_zero, sum_singleton, mul_sum]
    exact sum_congr rfl fun y _ => by rw [Finsupp.single_eq_same]; ring
  rw [he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x ∈ B, |f x| * η := sum_le_sum fun x hx => by
        rw [show f x * two i j ν (unit x) h - f x = f x * (two i j ν (unit x) h - 1) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left (hr x hx) (abs_nonneg _)
    _ ≤ η * W := by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hW hη

theorem sample_height {φ : Space → ℝ} {H : ℝ} (hH : ∀ x, |φ x| ≤ H) (R L : ℕ) (x : Site) :
    |sample R L φ x| ≤ H / (R:ℝ) ^ 3 := by
  have h0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  rw [sample_apply]
  split_ifs
  · rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3)]
    exact div_le_div_of_nonneg_right (hH _) (by positivity)
  · simpa using div_nonneg h0 (by positivity)

theorem scale_volume {H : ℝ} (hH : 0 ≤ H) {R : ℕ} (hR : 1 ≤ R) (A : ℕ) :
    H / (R:ℝ) ^ 3 * (2 * ((A * R : ℕ) : ℝ) + 1) ^ 3 ≤ H * (2 * A + 1) ^ 3 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h1 : 2 * ((A * R : ℕ) : ℝ) + 1 ≤ (2 * A + 1) * R := by push_cast; nlinarith
  calc _ ≤ H / (R:ℝ) ^ 3 * ((2 * A + 1) * R) ^ 3 := by gcongr
    _ = _ := by rw [mul_pow]; field_simp

theorem sample_weight {φ : Space → ℝ} {H : ℝ} (hH : ∀ x, |φ x| ≤ H) {R : ℕ} (hR : 1 ≤ R) (L : ℕ) :
    ∑ x ∈ box (L * R), |sample R L φ x| ≤ H * (2 * L + 1) ^ 3 := by
  refine (sum_le_card_nsmul _ _ _ fun x _ => sample_height hH R L x).trans ?_
  rw [Pressure.box_card, nsmul_eq_mul, mul_comm]
  push_cast
  have := scale_volume ((abs_nonneg _).trans (hH 0)) hR L
  push_cast at this
  exact this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
