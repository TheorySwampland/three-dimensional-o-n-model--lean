module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone.Dose

/-! The normalized cube average preserves constants. A zone weights
this average by its shape, so testing the constant one gives its mass.
All comparisons require inequalities only on the sampled sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)

variable (n : ℕ) (x : Point 2) (r : ℝ)

theorem avg_const (c : ℝ) : avg n x r (fun _ => c) = c := by
  have hc : 0 < ((cube n x r).card : ℝ) := Nat.cast_pos.mpr (cube_card_pos n x r)
  rw [avg, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hc.ne']

theorem avg_add (F G : Site → ℝ) :
    avg n x r (fun i => F i + G i) = avg n x r F + avg n x r G := by
  rw [avg, Finset.sum_add_distrib, add_div]
  rfl

theorem avg_sub (F G : Site → ℝ) :
    avg n x r (fun i => F i - G i) = avg n x r F - avg n x r G := by
  rw [avg, Finset.sum_sub_distrib, sub_div]
  rfl

theorem avg_mul (F : Site → ℝ) (c : ℝ) :
    avg n x r (fun i => F i * c) = avg n x r F * c := by
  rw [avg, ← Finset.sum_mul, mul_div_right_comm]
  rfl

theorem avg_const_mul (c : ℝ) (F : Site → ℝ) :
    avg n x r (fun i => c * F i) = c * avg n x r F := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  rfl

theorem abs_avg_le (F : Site → ℝ) :
    |avg n x r F| ≤ avg n x r (fun i => |F i|) := by
  rw [avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

variable {n x r} {F G : Site → ℝ} {c : ℝ}

theorem avg_mono (h : ∀ i ∈ cube n x r, F i ≤ G i) : avg n x r F ≤ avg n x r G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_nonneg (h : ∀ i ∈ cube n x r, 0 ≤ F i) : 0 ≤ avg n x r F :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

theorem avg_le_of_forall (h : ∀ i ∈ cube n x r, F i ≤ c) : avg n x r F ≤ c :=
  (avg_mono (G := fun _ => c) h).trans_eq (avg_const _ _ _ _)

theorem abs_avg_le_of_forall (h : ∀ i ∈ cube n x r, |F i| ≤ c) : |avg n x r F| ≤ c :=
  (abs_avg_le _ _ _ _).trans (avg_le_of_forall h)

namespace Zone

variable (D : Zone)

theorem sum_add (n : ℕ) (F G : Site → ℝ) :
    D.sum n (fun i => F i + G i) = D.sum n F + D.sum n G := by
  simp only [sum, mul_add, avg_add]

theorem sum_sub (n : ℕ) (F G : Site → ℝ) :
    D.sum n (fun i => F i - G i) = D.sum n F - D.sum n G := by
  simp only [sum, mul_sub, avg_sub]

theorem sum_mul (n : ℕ) (F : Site → ℝ) (c : ℝ) :
    D.sum n (fun i => F i * c) = D.sum n F * c := by
  simp only [sum, ← mul_assoc, avg_mul]

theorem sum_const_mul (n : ℕ) (c : ℝ) (F : Site → ℝ) :
    D.sum n (fun i => c * F i) = c * D.sum n F := by
  simp only [sum, mul_left_comm _ c, avg_const_mul]

theorem sum_const (n : ℕ) (c : ℝ) :
    D.sum n (fun _ => c) = D.sum n (fun _ => 1) * c := by
  simpa only [one_mul] using D.sum_mul n (fun _ => 1) c

theorem sum_linear (n : ℕ) (a b : ℝ) (F G : Site → ℝ) :
    D.sum n (fun i => a * F i + b * G i) = a * D.sum n F + b * D.sum n G := by
  rw [sum_add, sum_const_mul, sum_const_mul]

variable (hd : ∀ i ∈ D.sites n, 0 ≤ D.shape (point n i))
include hd

theorem sum_nonneg (h : ∀ i ∈ D.sites n, 0 ≤ F i) : 0 ≤ D.sum n F :=
  avg_nonneg fun i hi => mul_nonneg (hd i hi) (h i hi)

theorem sum_mono (h : ∀ i ∈ D.sites n, F i ≤ G i) : D.sum n F ≤ D.sum n G :=
  avg_mono fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hd i hi)

theorem sum_le_of_forall (h : ∀ i ∈ D.sites n, F i ≤ c) :
    D.sum n F ≤ D.sum n (fun _ => 1) * c :=
  (D.sum_mono (G := fun _ => c) hd h).trans_eq (D.sum_const n c)

theorem abs_sum_le (F : Site → ℝ) : |D.sum n F| ≤ D.sum n (fun i => |F i|) := by
  unfold sum
  refine (abs_avg_le _ _ _ _).trans (avg_mono ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hd i hi)]

theorem abs_sum_le_of_forall (h : ∀ i ∈ D.sites n, |F i| ≤ c) :
    |D.sum n F| ≤ D.sum n (fun _ => 1) * c :=
  (D.abs_sum_le hd F).trans (D.sum_le_of_forall hd h)

end Zone
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
