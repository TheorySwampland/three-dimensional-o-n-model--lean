module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Interpolation.Scale

/-! # Absorbing the product of interpolation weights -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation

open Real

variable {R N : ℝ} {d : ℕ}

private theorem root_bound (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) :
    R^(3/10:ℝ) + 1 ≤ order R * log R / 16 := by
  have hr₁ : 1 ≤ R := le_trans (one_le_exp_iff.mpr (by positivity)) hr
  have hm : 1 ≤ (order R:ℝ) := by exact_mod_cast order_pos hn hr
  have h₁ : R^(3/10:ℝ) ≤ R^(1/3:ℝ) :=
    rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
  have h₂ : R^(1/3:ℝ) < (order R:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : 48 ≤ log R := by linarith only [hn,log_linear hn hr]
  linarith only [hm, h₁, h₂, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (order R))]

private theorem square_root (hr : exp (N^200) ≤ R) :
    order R * log R / 6 ≤ R^(1/2:ℝ) := by
  have hr₀ := (exp_pos _).trans_le hr
  have h₁ : (order R:ℝ) ≤ R^(1/3:ℝ) := Nat.floor_le (by positivity)
  have h₂ : log R / 6 ≤ R^(1/6:ℝ) := by
    rw [rpow_def_of_pos hr₀]
    linarith only [add_one_le_exp (log R*(1/6))]
  rw [mul_div_assoc]
  refine (mul_le_mul h₁ h₂ (by linarith only [lower_log hr,show 0 ≤ N^200 by positivity])
    (by positivity)).trans_eq ?_
  rw [← rpow_add hr₀, show (1/3:ℝ)+1/6=1/2 by norm_num]

theorem expense (hn : 1000 ≤ N) (hr : exp (N^200) ≤ R) (hd : (d:ℝ) ≤ 6*N) :
    exp (5*order R) ^ d * exp (-(R^(1/2:ℝ))) +
      d * exp (5*order R) ^ d * (4 * R^(N^2:ℝ) * radius R ^ order R) ≤
      exp (-(R^(3/10:ℝ))) := by
  have hr₀ := (exp_pos _).trans_le hr
  have hm : 1 ≤ (order R:ℝ) := by exact_mod_cast order_pos hn hr
  have ht : 0 ≤ log R := le_trans (by positivity) (lower_log hr)
  have h₁ : (d:ℝ) * (5*order R) ≤ order R * log R / 16 := by
    have h : (d:ℝ)*5 ≤ log R / 16 := by linarith only [hd,hn,log_linear hn hr]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (order R))]
  have h₂ : log R * N^2 ≤ order R * log R / 16 := by
    have h : N^2 ≤ (order R:ℝ)/16 := by
      linarith only [log_large hn hr,log_floor hr,sq_nonneg N]
    linarith only [mul_le_mul_of_nonneg_left h ht]
  have h₃ : 4*(d:ℝ) ≤ order R * log R / 16 := by
    linarith only [h₁, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d),Nat.cast_nonneg (α:=ℝ) d]
  have hg : exp (5*order R)^d * exp (-(R^(1/2:ℝ))) ≤ exp (-(R^(3/10:ℝ))-1) := by
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    linarith only [h₁,root_bound hn hr,square_root hr,mul_nonneg (Nat.cast_nonneg (order R)) ht]
  have he : (d:ℝ) * exp (5*order R)^d * (4 * R^(N^2:ℝ) * radius R ^ order R) ≤
      exp (-(R^(3/10:ℝ))-1) := by
    have hw : 4*(d:ℝ) ≤ exp (4*d) := by linarith only [add_one_le_exp (4*d)]
    calc
      _ = (4*(d:ℝ)) * (exp (5*order R)^d * (R^(N^2:ℝ) * radius R ^ order R)) := by ring
      _ ≤ exp (4*d) * (exp (5*order R)^d * (R^(N^2:ℝ) * radius R ^ order R)) :=
        mul_le_mul_of_nonneg_right hw (by unfold radius; positivity)
      _ ≤ _ := by
        unfold radius
        rw [rpow_def_of_pos hr₀, rpow_def_of_pos hr₀, ← exp_natCast_mul, ← exp_natCast_mul,
          ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h₁,h₂,h₃,root_bound hn hr]
  refine (add_le_add hg he).trans ?_
  rw [← two_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Interpolation
end
