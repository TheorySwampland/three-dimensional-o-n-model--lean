module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both potentials use the same physical radius and smoothing
width. Their fourth difference prices have a fixed polynomial
bound in the cutoff scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Stream (physical soft)
open Ward.Cubic (Regular)
open Equator.Trace.Difference (Tensor)

def charge (n : ℕ) : ℝ := 2*((n:ℝ)+3)*80^2*49^3

theorem charge_pos (n : ℕ) : 0 < charge n := by unfold charge; positivity

variable {a b : Spacing} {u h : ℝ} {m r n : ℕ} {F : Tensor} {i j : Fin 3}

theorem physical_radius (t : Sizes a u h m) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val) :
    1 ≤ b.val * horizon a u ∧ b.val * horizon a u ≤ 80/u^2 := by
  have hu := t.positive
  have he : u ≤ 1 := t.fixed.trans t.unit
  have hM := Nat.cast_nonneg (α := ℝ) (horizon a u)
  refine ⟨le_trans ?_ (t.horizon_bounds.1.trans (mul_le_mul_of_nonneg_right hab hM)),?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [show u^2 ≤ 1 from pow_le_one₀ hu.le he]
  have h₁ := mul_le_mul_of_nonneg_right hba hM
  linarith only [h₁,t.horizon_bounds.2,show 80/u^2 = 2*(40/u^2) by ring]

theorem physical_gain (t : Sizes a u h m) (hab : a.val ≤ b.val) (hr : u^3/4 < a.val*r) :
    1 + 12/(b.val*(2*(r:ℝ)+1)) ≤ 49/u^3 := by
  have hu := t.positive
  have hb : 0 < b.val := b.property
  have hl : u^3/4 ≤ b.val*(2*(r:ℝ)+1) := by
    linarith only [hr,mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α := ℝ) r),
      hb,show 0 ≤ b.val*r by positivity]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12) (by positivity) hl
  have h₂ : 1 ≤ 1/u^3 :=
    (one_le_div (by positivity : 0 < u^3)).mpr (pow_le_one₀ hu.le (t.fixed.trans t.unit))
  exact (add_le_add h₂ h₁).trans_eq (by ring)

theorem bound_charge (t : Sizes a u h m) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val)
    (hr : u^3/4 < a.val*r) (n : ℕ) :
    2*((n:ℝ)+3)*(b.val * horizon a u)^2 * (1+12/(b.val*(2*(r:ℝ)+1)))^3 ≤
      charge n * u^(-13:ℝ) := by
  have hu := t.positive
  have hb : 0 < b.val := b.property
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (physical_radius t hab hba).2 2) (by positivity))
    (pow_le_pow_left₀ (by positivity) (physical_gain t hab hr) 3)
    (by positivity) (by positivity)).trans_eq ?_
  rw [charge,Real.rpow_neg hu.le,Real.rpow_ofNat]
  ring

theorem Input.charge (t : Sizes a u h m) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val)
    (hr : u^3/4 < a.val*r) (hf : Input b (horizon a u) ((n:ℝ)+3) (F i j)) :
    Regular b (Interpolation.charge n * u^(-13:ℝ)) 4 (physical b (soft r F) i j) :=
  (hf.regular (by positivity) (physical_radius t hab hba).1 r).mono
    (bound_charge t hab hba hr n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
