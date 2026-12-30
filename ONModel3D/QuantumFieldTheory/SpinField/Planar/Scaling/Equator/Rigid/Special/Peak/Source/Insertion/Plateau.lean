module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At separated insertions one fixed plateau detects the second
endpoint. Its complement avoids that endpoint, and the plateau
itself avoids the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord)
open scoped ContDiff

def plateau (ε : ℝ) := outside (ε/4)

theorem plateau_smooth (ε : ℝ) : ContDiff ℝ ∞ (plateau ε) :=
  smoothTransition.contDiff.comp (((smooth_chord 0).div_const _).sub contDiff_const)

variable {ε : ℝ} {z q : Point 2}

theorem plateau_first (hε : 0 < ε) : plateau ε 0 = 0 :=
  outside_zero (by positivity) (by rw [chord_self]; positivity)

theorem plateau_second (hε : 0 < ε) (hz : ε/2 ≤ chord 0 z) : plateau ε z = 1 := by
  have h : 2 ≤ chord 0 z / (ε/4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hz])
  unfold plateau outside
  exact smoothTransition.one_of_one_le (by linarith only [h])

theorem plateau_far_first (hε : 0 < ε) (h : plateau ε q ≠ 0) : ε/4 ≤ chord 0 q :=
  le_of_not_gt fun he => h (outside_zero (by positivity) he.le)

theorem plateau_far_second (hε : 0 < ε) (hz : ε ≤ chord 0 z) (h : plateau ε q ≠ 1) :
    (ε/4)^2 ≤ chord z q := by
  have hq : chord 0 q < ε/2 := lt_of_not_ge fun hq => h (plateau_second hε hq)
  have hb := (le_abs_self _).trans (chord_lipschitz (chord_lt z) (chord_lt q))
  have hs : ε/4 ≤ √(chord z q) := by linarith only [hb, hq, hz]
  exact (pow_le_pow_left₀ (by positivity) hs 2).trans_eq (Real.sq_sqrt (chord_mem _ _).1)

private theorem split_bound {t b c K M a d : ℝ}
    (h : t ∈ Icc (0 : ℝ) 1) (h₁ : |K| * (1 - t) ≤ M * a) (h₂ : |K| * t ≤ M * d) :
    |(b - c * t) * K| ≤ M * (a * |b| + d * |b - c|) := by
  rw [show b - c * t = (1 - t) * b + t * (b - c) by ring, add_mul]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1]
  calc
    _ = |K| * (1 - t) * |b| + |K| * t * |b - c| := by ring
    _ ≤ M * a * |b| + M * d * |b - c| :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    _ = _ := by ring

theorem plateau_bound (ε : ℝ) (z : Point 2) (b : Point 2 → ℝ)
    {K M : ℝ} (h₁ : |K| * (1 - plateau ε q) ≤ M * singular (chord 0 q))
    (h₂ : |K| * plateau ε q ≤ M * singular (chord z q)) :
    |(b q - b z * plateau ε q) * K| ≤ M * oscillation z b q :=
  split_bound (outside_mem _ _) h₁ h₂


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
