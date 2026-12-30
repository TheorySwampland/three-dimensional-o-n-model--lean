module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two magnetic windows are compared at the larger of their two radii
and their centre separation, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

variable {β : ℝ} {T : ℕ}

open Finset NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open Trial.Magnetic (Tag)
open Trial.Relay (offset offset_card_real offset_subset)
open Thermal.Dose (pair)

variable {ν : Scale.State} {α C : ℝ} {d r s : ℕ}

theorem first_row (hν : Row β ν) (d : ℕ) (x : Site) (S : Finset Site) :
    (∑ y ∈ S, Dose.pair ν x y) ≤ boxSum ν d + (S.card:ℝ) * Threshold.axial ν d := by
  simp only [pair_eq hν]
  rw [← sum_filter_add_sum_filter_not S (fun y => y-x ∈ box d)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_injOn (fun y => y-x)
      (fun _ _ _ _ he => sub_left_injective he) ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => hν.twoPoint_nonneg _)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hy).2
  · refine (sum_le_sum fun _ hy => hν.twoPoint_le_axial_of_notMem
      (mem_filter.mp hy).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (hν.axial_nonneg _)

private theorem normalize {x : ℝ} (j k : Trial.Magnetic.Tag) (hx : 0 ≤ x)
    (h : ∀ a ∈ j.2.1, (∑ b ∈ k.2.1, Dose.pair ν a b) ≤ (k.2.1.card:ℝ) * x) :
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

theorem near (a : Scale.Growth β ν α C T) (hd : 1 ≤ d) (hT : d ≤ T) (j k : Trial.Magnetic.Tag)
    {o : Site} (hk : k.2.1 = Trial.Relay.offset o r) (hr : d ≤ 4*r) :
    B ν j k ≤ |j.2.2| * |k.2.2| * (constant C * Threshold.axial ν d) := by
  have hc := a.constant_pos
  have hp := Critical.pointDecayConstant_pos
  have hg := Row.axial_pos a.free d
  refine normalize j k (mul_nonneg (constant_pos hc).le hg.le) fun x _ => ?_
  have hv : (d:ℝ)^3 ≤ 262144 * (k.2.1.card:ℝ) := by
    rw [hk]
    have he := pow_le_pow_left₀ (Nat.cast_nonneg d)
      (show (d:ℝ) ≤ 4*r by exact_mod_cast hr) 3
    linarith only [he,Trial.Relay.offset_card_real o r]
  refine (first_row a.free d x k.2.1).trans
    ((add_le_add (a.volume hd hT).2 le_rfl).trans ?_)
  unfold constant
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hg.le) hc.le,
    show 0 ≤ (k.2.1.card:ℝ) * (Critical.pointDecayConstant * 2^3 * C * Threshold.axial ν d) by positivity]

theorem windows (a : Scale.Growth β ν α C T) (hd : 1 ≤ d) (hT : d ≤ T) (j k : Trial.Magnetic.Tag)
    {o p : Site} (hj : j.2.1 = Trial.Relay.offset o r) (hk : k.2.1 = Trial.Relay.offset p s)
    (he : d = max (max r s) ⌊dist o p⌋₊) :
    B ν j k ≤ |j.2.2| * |k.2.2| * (constant C * Threshold.axial ν d) := by
  by_cases hs : d ≤ 4*s
  · exact near a hd hT j k hk hs
  by_cases hr : d ≤ 4*r
  · rw [symm ν j k,mul_comm |j.2.2|]
    exact near a hd hT k j hj hr
  have hc := a.constant_pos
  have hp := Critical.pointDecayConstant_pos
  have hg := Row.axial_pos a.free d
  refine normalize j k (mul_nonneg (constant_pos hc).le hg.le) fun x hx => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  have hx' := Prediction.gap_le.mpr (Trial.Relay.offset_subset o r (hj ▸ hx))
  have hy' := Prediction.gap_le.mpr (Trial.Relay.offset_subset p s (hk ▸ hy))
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
  refine (Row.twoPoint_le_density a.free hd (by decide : 0 < 2) hdist').trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (a.density d hd hT).2 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hg.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
