module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Depth
import Mathlib.Tactic.Positivity

/-! On the common disk retain the actual solutions and their
terminal approximants, with the two parameters (the depth and
the small source) independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

structure Family (M : ℕ) (C b D γ L s r : ℝ) (curve : ℂ → Data E U)
    (start : ℂ → U → E) (advance : ℂ → ℕ → E → E) where
  patch : Patch M C b D γ L s r curve start advance
  path : (ℕ → Bool) → ℂ → State E U
  solves : ∀ m, Branch b D γ C L s curve start advance m (path m)

theorem Patch.family [CompleteSpace E] [CompleteSpace U]
    (h : Patch M C b D γ L s r curve start advance) :
    Nonempty (Family M C b D γ L s r curve start advance) := by
  choose X hx using h.exists_branch
  exact ⟨⟨h,X,hx⟩⟩

namespace Family

variable (f : Family M C b D γ L s r curve start advance)

def v (m : ℕ → Bool) (t : ℂ) : U := (f.path m t).v

def B (m : ℕ → Bool) (t : ℂ) (j : ℕ) : E := (curve t).field (f.path m t) j

theorem zero (m : ℕ → Bool) : f.v m 0 = 0 ∧ ∀ j, f.B m 0 j = 0 :=
  f.patch.origin (f.solves m)

theorem v_smooth [CompleteSpace U] (m : ℕ → Bool) :
    DifferentiableOn ℂ (f.v m) (ball 0 s) := f.patch.tilt (f.solves m)

theorem B_smooth [CompleteSpace E] (m : ℕ → Bool) (j : ℕ) :
    DifferentiableOn ℂ (fun t => f.B m t j) (ball 0 s) := f.patch.activity (f.solves m) j

variable {t : ℂ} (ht : t ∈ ball (0:ℂ) s)
include ht

theorem v_le (m : ℕ → Bool) : ‖f.v m t‖ ≤ price C L * ‖t‖ := by
  have h := (f.solves m t ht).small.start
  rw [show (0 : State E U).v = 0 from rfl,sub_zero] at h
  exact h

theorem B_le (m : ℕ → Bool) (j : ℕ) : ‖f.B m t j‖ ≤ 2 * (price C L * ‖t‖ * rate b D γ^j) := by
  have hu := f.patch.trial t ht
  have h := field_close hu.scale hu.bounds (f.solves m t ht).small j
  rw [Data.field_zero,sub_zero] at h
  exact h

theorem background : Background (start t) (advance t) (f.v full t) (f.B full t) :=
  ((f.patch.trial t ht).result (f.solves full t ht)).2.2

theorem stopped (m : ℕ) : f.B (stop m) t 0 = start t (f.v (stop m) t) ∧
    (∀ j < m, f.B (stop m) t (j+1) = advance t j (f.B (stop m) t j)) ∧
    (curve t).Q m (f.B (stop m) t m) = 0 := (f.solves (stop m) t ht).stopped

theorem v_error (m : ℕ) : ‖f.v (stop m) t - f.v full t‖ ≤ 2*price C L/2^m := by
  have h := Match.stop_full (curve t) (start t) (advance t) m
  exact (h.tilt (f.solves _ t ht) (f.solves _ t ht)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (f.patch.cost_le ht)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))

theorem B_error {j m : ℕ} (hj : j ≤ m) :
    ‖f.B (stop m) t j - f.B full t j‖ ≤ 4*price C L*rate b D γ^j/2^(m-j) := by
  have h := Match.stop_full (curve t) (start t) (advance t) m
  have hu := f.patch.trial t ht
  exact (h.activity hu.scale hu.bounds hu.bounds (f.solves _ t ht) (f.solves _ t ht) hj).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (f.patch.cost_le ht) (by norm_num : (0:ℝ) ≤ 4))
        (pow_nonneg hu.scale.rate_pos.le _)) (by positivity))

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
