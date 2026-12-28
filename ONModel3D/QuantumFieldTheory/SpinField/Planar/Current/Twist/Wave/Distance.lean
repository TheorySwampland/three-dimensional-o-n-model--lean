module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Cube
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Limit

/-! The folded phase difference is bounded by the smaller of its
amplitude and the time displacement times the imposed slope. This gives
a bounded test for the thermodynamic limit at a fixed period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open StatisticalMechanics Susceptibility
open PhaseDiagram.Threshold (Cube Side project)
open Profile (projection)
open Kernel (lift project_lift)

variable {q : ℕ} [NeZero q]

theorem distance (t : ZMod (2*q)) (n : ℤ) : |profile (t + (n : ZMod (2*q))) - profile t| ≤ |n| := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc]
    have h := distance_step (t + ((n:ℤ) : ZMod (2*q)))
    rw [abs_le] at h
    rw [abs_of_nonneg (Int.natCast_nonneg n),abs_le] at ih
    rw [abs_of_nonneg (by omega : (0:ℤ) ≤ n+1),abs_le]
    omega
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,← add_sub_assoc]
    have h := distance_step (t + ((-(n:ℤ)) : ZMod (2*q)) - 1)
    rw [sub_add_cancel,abs_le] at h
    rw [Int.cast_neg,abs_neg,abs_of_nonneg (Int.natCast_nonneg n),abs_le] at ih
    rw [Int.cast_neg,abs_of_nonpos (by omega : -(n:ℤ)-1 ≤ 0),abs_le]
    omega

def weight (q : ℕ) (μ : ℝ) (z : Site) : ℝ :=
  Real.cosh (μ * min (q:ℝ) |(z 0 : ℝ)|) - 1

theorem weight_nonneg (q : ℕ) (μ : ℝ) (z : Site) : 0 ≤ weight q μ z :=
  sub_nonneg.mpr (Real.one_le_cosh _)

theorem weight_upper (q : ℕ) (μ : ℝ) (z : Site) :
    weight q μ z ≤ Real.cosh (μ * z 0) - 1 := by
  refine sub_le_sub ?_ le_rfl
  rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg (le_min (Nat.cast_nonneg (α := ℝ) q) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) (abs_nonneg _)

theorem weight_cap (q : ℕ) (μ : ℝ) (z : Site) :
    |weight q μ z| ≤ Real.cosh (μ * q) := by
  rw [abs_of_nonneg (weight_nonneg _ _ _)]
  refine (sub_le_self _ zero_le_one).trans ?_
  rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg (le_min (Nat.cast_nonneg (α := ℝ) q) (abs_nonneg _)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) (abs_nonneg _)

theorem phase_cost {L : Side} (hd : 2*q ∣ L.val) (μ : ℝ) (x y : Cube L) :
    Real.cosh (phase hd μ x - phase hd μ y) - 1 ≤ weight q μ (lift (y-x)) := by
  let p := projection L hd
  let n := lift (y-x) 0
  have h : p y = p x + (n : ZMod (2*q)) := by
    have e : p (project L (lift (y-x))) = (n : ZMod (2*q)) := by
      change ZMod.castHom hd (ZMod (2*q)) (n : ZMod L.val) = _
      rw [map_intCast]
    rw [project_lift,map_sub] at e
    exact (sub_eq_iff_eq_add'.mp e)
  have h₁ : |profile (p y) - profile (p x)| ≤ |n| := by
    rw [h]
    exact distance _ _
  have h₂ : |profile (p y) - profile (p x)| ≤ (q:ℤ) := by
    have hx := level_bounds q (p x).val
    have hy := level_bounds q (p y).val
    unfold profile
    rw [abs_le]
    omega
  refine sub_le_sub ?_ le_rfl
  rw [phase,phase,← mul_sub,Real.cosh_le_cosh,abs_mul,abs_mul,
    abs_of_nonneg (le_min (Nat.cast_nonneg (α := ℝ) q) (abs_nonneg _)),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (le_min (by exact_mod_cast h₂) (by exact_mod_cast h₁))
    (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
