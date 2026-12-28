module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Testing a real two-copy swap against an unbounded observable.
The two tails are estimated under their own laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries

variable {Ω B : Type} {s : Finset Ω} {q : Ω → ℝ} {b : Ω → B}
    {δ K T : ℝ} {σ : Ω → Ω → Ω}

def total (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (F : Ω → Ω → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, twin s q b x y * F x y

def mix (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (σ : Ω → Ω → Ω) (δ : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ G : Ω → Ω → ℝ, (∀ x y, |G x y| ≤ T) →
    |total s q b G - total s q b (fun x y => G (σ x y) (σ y x))| ≤ T * δ

theorem total_congr {F G : Ω → Ω → ℝ}
    (he : ∀ x ∈ s, ∀ y ∈ s, b x = b y → F x y = G x y) :
    total s q b F = total s q b G := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  by_cases h : b x = b y
  · rw [he x hx y hy h]
  simp [twin, kernel, Ne.symm h]

theorem total_mono (hq : ∀ x ∈ s, 0 ≤ q x) {F G : Ω → Ω → ℝ}
    (he : ∀ x y, F x y ≤ G x y) :
    total s q b F ≤ total s q b G :=
  sum_le_sum fun _ hx => sum_le_sum fun _ hy =>
    mul_le_mul_of_nonneg_left (he _ _) (twin_nonneg hq b hx hy)

theorem total_add (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (F G : Ω → Ω → ℝ) :
    total s q b (fun x y => F x y + G x y) = total s q b F + total s q b G := by
  simp only [total, mul_add, sum_add_distrib]

theorem joint_coeff (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (k : ℕ) (f : Ω → Ω → Direction) :
    coeff k (joint s q b f) =
      total s q b (fun x y => coeff k (f x y)) := by
  simp only [joint, total, map_sum, coeff_C_mul]

def cut (T z : ℝ) : ℝ := if |z| ≤ T then z else 0

theorem cut_size (ht : 0 < T) (z : ℝ) : |cut T z| ≤ T := by
  unfold cut
  split
  · assumption
  rw [abs_zero]
  exact ht.le

theorem cut_error (ht : 0 < T) (z : ℝ) : |z - cut T z| ≤ z^2 / T := by
  unfold cut
  split
  · rw [sub_self, abs_zero]
    positivity
  next hz =>
    rw [sub_zero, le_div_iff₀ ht, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) (abs_nonneg _)

theorem cut_tail (hq : ∀ x ∈ s, 0 ≤ q x) (ht : 0 < T) {F : Ω → Ω → ℝ}
    (h : total s q b (fun x y => F x y ^ 2) ≤ K) :
    |total s q b F - total s q b (fun x y => cut T (F x y))| ≤ K / T := by
  refine le_trans ?_ (div_le_div_of_nonneg_right h ht.le)
  unfold total
  rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (twin_nonneg hq b hx hy), ← div_eq_mul_inv, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cut_error ht _) (twin_nonneg hq b hx hy)

/-- The observable G is usually the explicitly crossed version of F.
Only equality on pairs having the same base record is needed. -/
theorem truncate (hq : ∀ x ∈ s, 0 ≤ q x) (ht : 0 < T) (hm : mix s q b σ δ)
    {F G : Ω → Ω → ℝ}
    (he : ∀ x ∈ s, ∀ y ∈ s, b x = b y → F (σ x y) (σ y x) = G x y)
    (hf : total s q b (fun x y => F x y ^ 2) ≤ K)
    (hg : total s q b (fun x y => G x y ^ 2) ≤ K) :
    |total s q b F - total s q b G| ≤ T * δ + 2 * K / T := by
  have h := hm T ht.le (fun x y => cut T (F x y)) (fun _ _ => cut_size ht _)
  have hu : total s q b (fun x y => cut T (F (σ x y) (σ y x))) =
      total s q b (fun x y => cut T (G x y)) :=
    total_congr fun x hx y hy hxy => congrArg (cut T) (he x hx y hy hxy)
  rw [hu] at h
  have hg' := cut_tail hq ht hg
  rw [abs_sub_comm] at hg'
  exact (abs_sub_le _ _ _).trans ((add_le_add (cut_tail hq ht hf)
    ((abs_sub_le _ _ _).trans (add_le_add h hg'))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
