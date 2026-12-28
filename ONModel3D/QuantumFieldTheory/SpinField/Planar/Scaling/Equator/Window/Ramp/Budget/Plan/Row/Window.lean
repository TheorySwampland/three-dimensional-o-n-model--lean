module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two magnetic windows are compared at the larger of their two
radii and their centre separation. For overlapping windows the
susceptibility is summed before dividing by their cardinalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open Trial.Magnetic (Tag)
open Trial.Relay (offset offset_card_real offset_subset)
open Thermal.Dose (pair)

def constant (C : ℝ) := 262144*C + 1 + pointDecayConstant * 2^3 * C

variable {ν : Scale.State} {α C : ℝ} {d r s : ℕ}

theorem constant_pos (hc : 0 < C) : 0 < constant C := by
  have := pointDecayConstant_pos
  unfold constant
  positivity

theorem first_row (hν : IsFreeBoundaryState betaChi ν) (d : ℕ) (x : Site) (S : Finset Site) :
    (∑ y ∈ S, pair ν x y) ≤ boxSum ν d + (S.card:ℝ) * axial ν d := by
  simp only [pair_eq hν]
  rw [← sum_filter_add_sum_filter_not S (fun y => y-x ∈ box d)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_injOn (fun y => y-x)
      (fun _ _ _ _ he => sub_left_injective he) ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => twoPoint_nonneg hν _)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2
  · refine (sum_le_sum fun _ hy => twoPoint_le_axial_of_notMem hν
      (mem_filter.mp hy).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (axial_nonneg hν _)

private theorem normalize {x : ℝ} (j k : Tag) (hx : 0 ≤ x)
    (h : ∀ a ∈ j.2.1, (∑ b ∈ k.2.1, pair ν a b) ≤ (k.2.1.card:ℝ) * x) :
    B ν j k ≤ |j.2.2| * |k.2.2| * x := by
  unfold B
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  rcases eq_or_ne (j.2.1.card:ℝ) 0 with hj|hj
  · rw [hj,zero_mul,mul_zero]
    positivity
  rcases eq_or_ne (k.2.1.card:ℝ) 0 with hk|hk
  · rw [hk,zero_mul,mul_zero,mul_zero]
    positivity
  exact le_of_eq (by field_simp)

theorem near (a : Scale.Growth ν α C) (hd : 1 ≤ d) (j k : Tag)
    {o : Site} (hk : k.2.1 = offset o r) (hr : d ≤ 4*r) :
    B ν j k ≤ |j.2.2| * |k.2.2| * (constant C * axial ν d) := by
  have hc := a.constant_pos
  have hp := pointDecayConstant_pos
  have hg := axial_pos a.free d
  refine normalize j k (mul_nonneg (constant_pos hc).le hg.le) fun x _ => ?_
  have hv : (d:ℝ)^3 ≤ 262144 * (k.2.1.card:ℝ) := by
    rw [hk]
    have he := pow_le_pow_left₀ (Nat.cast_nonneg d)
      (show (d:ℝ) ≤ 4*r by exact_mod_cast hr) 3
    linarith only [he,offset_card_real o r]
  refine (first_row a.free d x k.2.1).trans
    ((add_le_add (a.volume hd).2 le_rfl).trans ?_)
  unfold constant
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hg.le) hc.le,
    show 0 ≤ (k.2.1.card:ℝ) * (pointDecayConstant * 2^3 * C * axial ν d) by positivity]

theorem windows (a : Scale.Growth ν α C) (hd : 1 ≤ d) (j k : Tag)
    {o p : Site} (hj : j.2.1 = offset o r) (hk : k.2.1 = offset p s)
    (he : d = max (max r s) ⌊dist o p⌋₊) :
    B ν j k ≤ |j.2.2| * |k.2.2| * (constant C * axial ν d) := by
  by_cases hs : d ≤ 4*s
  · exact near a hd j k hk hs
  by_cases hr : d ≤ 4*r
  · rw [symm ν j k,mul_comm |j.2.2|]
    exact near a hd k j hj hr
  have hc := a.constant_pos
  have hp := pointDecayConstant_pos
  have hg := axial_pos a.free d
  refine normalize j k (mul_nonneg (constant_pos hc).le hg.le) fun x hx => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  have hx' := Prediction.gap_le.mpr (offset_subset o r (hj ▸ hx))
  have hy' := Prediction.gap_le.mpr (offset_subset p s (hk ▸ hy))
  have hdist : ⌊dist o p⌋₊ = Prediction.gap o p := by
    rw [dist_comm,← Prediction.gap_cast,Nat.floor_natCast]
  have hl : d ≤ 2 * Prediction.gap x y := by
    have h₁ := Prediction.gap_triangle o x p
    have h₂ := Prediction.gap_triangle x y p
    rw [Prediction.gap_symm y p] at h₂
    omega
  have hdist' : (d:ℝ) ≤ ((2:ℕ):ℝ) * ‖y - x‖ := by
    rw [← dist_eq_norm,← Prediction.gap_cast]
    exact_mod_cast hl
  rw [pair_eq a.free]
  refine (twoPoint_le_density a.free hd (by decide : 0 < 2) hdist').trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (a.density d hd).2 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hg.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
end
