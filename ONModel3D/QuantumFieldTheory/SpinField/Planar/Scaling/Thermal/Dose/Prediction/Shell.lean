module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Plate

/-! Every nonsingleton group admits a full prediction shell. A group
whose proposed radius lies below the fixed threshold must be a singleton.
The radius comparison still holds at scale one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [DecidableEq I] {x : I → LatticeBond} {r : I → ℝ}
  {B η : ℝ} {A : Finset I} {i j : I} {k : ℕ}

theorem pair_radius (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B)
    (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    (k : ℝ) * gap (x i) (x j) ≤ radius B η x r A := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have h₁ := dist_le_size (B := B) (x := x) (η := η) (r := r) hi hj
  rw [distance,ite_eq_right hne] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right hb (gap_pos (x i) (x j)).le).trans h₁
  have h₃ := one_le_mul_of_one_le_of_one_le hk' (gap_one (x i) (x j))
  linarith only [h₂,h₃,size_lt B η x r A]

theorem shell_large (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B)
    (hr : k ≤ radius B η x r A) (hi : i ∈ A) (hj : j ∈ A) :
    (k : ℝ) * gap (x i) (x j) ≤ radius B η x r A := by
  by_cases h : i = j
  · subst j
    simpa [gap] using (Nat.cast_le.mpr hr : (k : ℝ) ≤ radius B η x r A)
  · exact pair_radius hk hb hi hj h

theorem shell_single (hk : 0 < k) (hb : 64 * (k : ℝ) ≤ B)
    (hr : radius B η x r A < k) (hi : i ∈ A) : A = {i} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => ?_⟩
  by_contra he
  have h := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) k) (gap_one (x j) (x i))
  exact hr.not_ge (Nat.cast_le.mp (h.trans (pair_radius hk hb hj hi he)))

def scale (k : ℕ) (η : ℝ) : ℝ := η / (64 * k)

theorem scale_pos (hk : 0 < k) (hη : 0 < η) : 0 < scale k η := by
  unfold scale
  positivity

theorem scale_active (hk : 0 < k) (hr : k ≤ radius B η x r A) (hi : i ∈ A) :
    scale k η * r i ≤ radius B η x r A := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hr' : 1 ≤ (radius B η x r A : ℝ) := hk'.trans (Nat.cast_le.mpr hr)
  have h := (near_le_size hi).trans_lt (size_lt B η x r A)
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h,hr',le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ)
    (radius B η x r A)) hk']

theorem scale_inactive (hk : 0 < k) (hr : radius B η x r A < k) (hi : i ∈ A) :
    scale k η * r i ≤ 1 := by
  have hr' : (radius B η x r A : ℝ)+1 ≤ k := by exact_mod_cast (show radius B η x r A+1 ≤ k from hr)
  have h := (near_le_size hi).trans_lt (size_lt B η x r A)
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h,hr',Nat.cast_nonneg (α := ℝ) k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
