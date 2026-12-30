module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Near
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed positive sensor radius gives a uniform chordal
Lipschitz estimate for all probe positions selected by the window.
Such a probe misses the first insertion at sufficiently small radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Profile.Insertion (kernel kernel_zero kernel_compact kernel_smooth)

structure ProbeBound (n h : ℝ) where
  B : ℝ
  nonnegative : 0 ≤ B
  fixed : ∀ p, Cap.window n p ≠ 0 → probe h p 0 = 0
  bounded : ∀ p q, |probe h p q| ≤ B
  difference : ∀ p, Cap.window n p ≠ 0 → ∀ q z,
    |probe h p q - probe h p z| ≤ B * √(chord z q)

variable {n h : ℝ} {q z p : Point 2} (H : WindowBound n)

theorem active_radius (hp : Cap.window n p ≠ 0) : H.δ ≤ ‖p‖ ∧ ‖p‖ ≤ H.R :=
  H.active 0 (by simpa using H.gap.le) p (by simpa using hp)

private theorem probe_support (hh : 0 < h) (hp : Cap.window n p ≠ 0)
    (hq : probe h p q ≠ 0) : ‖q‖ ≤ H.R + h := by
  have hu : ‖q - p‖ < h := lt_of_not_ge fun he => hq (kernel_zero hh he)
  rw [norm_sub_rev] at hu
  exact (norm_le_norm_add_norm_sub p q).trans (add_le_add (active_radius H hp).2 hu.le)

theorem probe_bound (hh : 0 < h) (hd : h ≤ H.δ) : Nonempty (ProbeBound n h) := by
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (kernel_compact hh) (kernel_smooth h) (by simp)
  obtain ⟨A, ha⟩ := (kernel_smooth h).continuous.bounded_above_of_compact_support (kernel_compact hh)
  have ha₀ := (norm_nonneg _).trans (ha 0)
  let r := H.R + h
  let c := chordFloor r 1
  have hc : 0 < c := chordFloor_pos r one_pos
  let B := max A (max (L * (1 + (r + 1)^2)) (2 * A / √c))
  have h₁ : A ≤ B := le_max_left _ _
  have h₂ : (L : ℝ) * (1 + (r + 1)^2) ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₃ : 2 * A / √c ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hB := ha₀.trans h₁
  have he (p q : Point 2) : |probe h p q| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact ha _
  refine ⟨B, hB, ?_, fun p q => (he p q).trans h₁, ?_⟩
  · intro p hp
    exact kernel_zero hh (by rw [zero_sub, norm_neg]; exact hd.trans (active_radius H hp).1)
  intro p hp q z
  have hs : ‖q‖ ≤ r ∨ ‖z‖ ≤ r ∨ (probe h p q = 0 ∧ probe h p z = 0) := by
    by_cases hq : probe h p q = 0
    · by_cases hz : probe h p z = 0
      · exact .inr (.inr ⟨hq, hz⟩)
      exact .inr (.inl (probe_support H hh hp hz))
    exact .inl (probe_support H hh hp hq)
  rcases or_assoc.mpr hs with hs | hs
  · rcases le_total (dist q z) 1 with ht | ht
    · have hb : ‖q‖ ≤ r+1 ∧ ‖z‖ ≤ r+1 := by
        have hq := norm_le_norm_add_norm_sub q z
        have hz := norm_le_norm_add_norm_sub z q
        rw [← dist_eq_norm] at hq
        rw [← dist_eq_norm, dist_comm] at hz
        rcases hs with hq' | hz' <;> constructor <;> linarith
      have hh' := hl.dist_le_mul (q-p) (z-p)
      rw [dist_eq_norm (q-p), sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm q z] at hh'
      rw [← Real.dist_eq]
      refine (hh'.trans (mul_le_mul_of_nonneg_left (near_chord hb.2 hb.1) L.coe_nonneg)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)
    have hz : c ≤ chord z q := by
      rcases hs with hq | hz
      · rw [Cap.chord_comm]
        exact far_chord one_pos hq ht
      exact far_chord one_pos hz (by rwa [dist_comm])
    refine (abs_sub _ _).trans ((add_le_add (he p q) (he p z)).trans ?_)
    rw [← two_mul]
    exact ((div_le_iff₀ (Real.sqrt_pos.mpr hc)).mp h₃).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) hB)
  rw [hs.1, hs.2, sub_zero, abs_zero]
  exact mul_nonneg hB (Real.sqrt_nonneg _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
