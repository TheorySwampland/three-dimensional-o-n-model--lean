module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Geometry
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The input normalization cancels exactly the total energy. The
remaining exponent counts the position differences. One extra
power controls polynomial losses in successive grid comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology

variable {q m : ℕ}

open Band.Path (pathRate)

local notation "b" => (width m:ℝ)

private theorem balance (m n l : ℕ) (γ : ℝ) :
    ((width m:ℝ)^(-(γ+(l:ℝ))))^n * ((width m:ℝ)^γ)^n = (Grid.mesh (width m) n)^l := by
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  rw [← mul_pow,← Real.rpow_add hb,show -(γ+(l:ℝ)) + γ = -(l:ℝ) by ring,
    Real.rpow_neg hb.le,Real.rpow_natCast,Grid.mesh,inv_pow,inv_pow,pow_right_comm]

private theorem offset (γ : ℝ) {n d : ℕ} (h : d ≤ n) :
    (b^(-γ))^(n-d) = ((b^(-γ))^d)⁻¹ * (b^(-γ))^n := by
  have hp : 0 < b^(-γ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (width_pos m)) _
  conv_rhs =>
    rw [← Nat.add_sub_of_le h,pow_add,inv_mul_cancel_left₀ (pow_pos hp d).ne']

theorem difference_rate (m d l N A : ℕ) (γ : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ n ≥ d,
      pathRate m (γ+l) N (n-d) * pathRate m (-γ) A n ≤
        C * (n+1:ℝ)^(N+A) * (Grid.mesh (width m) n)^l := by
  let C := (((width m:ℝ)^(-(γ+(l:ℝ))))^d)⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
  refine ⟨C,hC,fun n hn => ?_⟩
  rw [pathRate,pathRate,neg_neg,offset _ hn]
  have hn' : ((n-d:ℕ)+1:ℝ)^N ≤ (n+1:ℝ)^N :=
    pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr (Nat.sub_le ..)) le_rfl) _
  rw [← balance,pow_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn'
    (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)))
    (mul_nonneg (by positivity : 0 ≤ (n+1:ℝ)^A)
      (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) γ) n))).trans_eq ?_
  ring
private theorem eventual_price (hb : 1 < b) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+2)^A * Grid.mesh (width m) n ≤ 1 := by
  have h₀ : 0 ≤ b⁻¹ := inv_nonneg.mpr (zero_le_one.trans hb.le)
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one A h₀
    (inv_lt_one_of_one_lt₀ hb)).comp (tendsto_add_atTop_nat 2)).mul_const (b^2)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,pow_add,
    inv_pow,mul_inv,mul_assoc,inv_mul_cancel₀ (show b^2 ≠ 0 by positivity),mul_one] at hn
  exact hn

theorem comparison_rate (hb : 1 < b) (d N A : ℕ) (γ : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (b^(-(γ+((N+1:ℕ):ℝ))))^(n-d) * pathRate m (-γ) A (n+1) ≤
        C * (Grid.mesh (width m) n)^N := by
  let C := ((b^(-(γ+((N+1:ℕ):ℝ))))^d)⁻¹ * b^γ
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop d,eventual_price hb A] with n hn h
  have h₀ := (Grid.mesh_pos (width_pos m) n).le
  calc
    _ = (C * (Grid.mesh (width m) n)^N) * (((n:ℝ)+2)^A * Grid.mesh (width m) n) := by
      rw [offset _ hn,pathRate,neg_neg,pow_succ (b^γ),Nat.cast_succ n]
      have he := balance m n (N+1) γ
      rw [pow_succ] at he
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      unfold C
      linear_combination ((b^(-(γ+((N+1:ℕ):ℝ))))^d)⁻¹ * b^γ * ((n:ℝ)+2)^A * he
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg h₀ _)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
