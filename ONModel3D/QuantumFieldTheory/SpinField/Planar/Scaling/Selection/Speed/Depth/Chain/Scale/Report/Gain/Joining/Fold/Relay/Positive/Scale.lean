module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lag of at most one quarter of the depth leaves room for the
two ordinary reference experiments, including the previous one.
The radius of the auxiliary calibration ring grows exponentially. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Restore.Terminal (parent)
open Layout (height)
open scoped Classical Topology

variable {m j i : ℕ} {r τ ρ : Spacing}
local notation "b" => (width m:ℝ)

structure Scale (m j : ℕ) (r : Spacing) : Prop where
  lower : (width m:ℝ)^(3*(j:ℝ)/4) ≤ r.val
  upper : r.val ≤ (width m:ℝ)^j

theorem scale (hm : 1 < width m) (hi : 4*i ≤ j)
    (hr : r.val = (width m:ℝ)^j/(width m:ℝ)^i) : Scale m j r := by
  have hb : 1 < b := by exact_mod_cast hm
  have hp := zero_lt_one.trans hb
  refine ⟨?_,?_⟩
  · rw [hr,← rpow_natCast,← rpow_natCast,← Real.rpow_sub hp]
    have hi' : 4*(i:ℝ) ≤ j := by exact_mod_cast hi
    exact rpow_le_rpow_of_exponent_le hb.le (by linarith only [hi'])
  rw [hr]
  exact div_le_self (by positivity) (one_le_pow₀ hb.le)

theorem ranges (hm : 1 < width m) (hτ : τ.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, Scale m j r →
      Range m j (height τ r) ∧ Range m (j-1) (height τ (parent m r)) := by
  have hb : 1 < b := by exact_mod_cast hm
  have hb₀ := zero_lt_one.trans hb
  have hl := log_pos hb
  filter_upwards [eventually_ge_atTop 1,TreeJet.Leaf.absorb (show 0 < log b / 12 by positivity)
    (exp (log b/3)/τ.val)] with j hj he r hr
  have hh : exp (log b/3) ≤ exp (log b/12*j)*τ.val := (div_le_iff₀ τ.property).mp he
  have hu : 0 < b^j := pow_pos hb₀ _
  let d : Spacing := ⟨τ.val*r.val/b^j,div_pos (mul_pos τ.property r.property) hu⟩
  have h₀ : d.val ≤ 1 := (div_le_one hu).mpr
    ((mul_le_of_le_one_left r.property.le hτ).trans hr.upper)
  have h₁ : b^(-((j-1:ℕ):ℝ)/3) ≤ d.val := by
    refine (le_div_iff₀ hu).mpr (le_trans ?_ (mul_le_mul_of_nonneg_left hr.lower τ.property.le))
    have hu' := mul_le_mul_of_nonneg_right hh (exp_pos (log b*(-(j:ℝ)/3)+(log b*j))).le
    rw [← rpow_natCast b j,rpow_def_of_pos hb₀,rpow_def_of_pos hb₀,rpow_def_of_pos hb₀,
      Nat.cast_sub hj,Nat.cast_one]
    rw [← exp_add] at hu' ⊢
    rw [mul_right_comm,← exp_add,mul_comm _ τ.val] at hu'
    rw [show log b * (-((j:ℝ) - 1)/3) + log b * j =
      log b/3 + (log b*(-(j:ℝ)/3) + log b*j) by ring,
      show log b * (3*(j:ℝ)/4) = log b/12*j + (log b*(-(j:ℝ)/3) + log b*j) by ring]
    exact hu'
  have h₂ : b^(-(j:ℝ)/3) ≤ d.val :=
    (rpow_le_rpow_of_exponent_le hb.le (div_le_div_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr (Nat.sub_le j 1))) (by norm_num))).trans h₁
  refine ⟨⟨d,h₂,h₀,?_⟩,d,h₁,h₀,?_⟩
  · rw [height,show d.val = τ.val*r.val/b^j from rfl,mul_div_cancel₀ _ hu.ne']
  have hj' : b^j = b^(j-1)*b := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [pow_succ]
  rw [height,show d.val = τ.val*r.val/b^j from rfl,hj',← div_div,← mul_div_assoc (b^(j-1)) _ b,
    mul_div_cancel₀ _ (pow_pos hb₀ (j-1)).ne',parent]
  rw [mul_div_assoc]

theorem size (hm : 1 < width m) (τ ρ : Spacing) (hρ : ρ.val ≤ 1) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, Scale m j r →
      exp (log b/2*j) ≤ (Layout.diameter ρ τ r:ℝ) := by
  have hb : 1 < b := by exact_mod_cast hm
  have hb₀ := zero_lt_one.trans hb
  have hl := log_pos hb
  filter_upwards [TreeJet.Leaf.absorb (show 0 < log b / 4 by positivity)
    (3/(ρ.val*τ.val))] with j he r hr
  have ht := (div_le_iff₀ (mul_pos ρ.property τ.property)).mp he
  have h₁ := mul_le_mul_of_nonneg_right ht (exp_pos (log b/2*j)).le
  rw [mul_right_comm,← exp_add,show log b/4*j+log b/2*j = log b*(3*j/4) by ring,
    ← rpow_def_of_pos hb₀] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hr.lower (mul_pos ρ.property τ.property).le)
  have h₃ := mul_lt_mul_of_pos_left (Layout.le_height τ r) ρ.property
  have h₄ : ρ.val*(height τ r:ℝ) < (Layout.diameter ρ τ r:ℝ)+1 := Nat.lt_floor_add_one _
  have h₅ : 1 ≤ exp (log b/2*j) := one_le_exp_iff.mpr (by positivity)
  linarith only [h₂,h₃,h₄,h₅,hρ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
