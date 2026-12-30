module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The translated velocity is uniformly bounded on the diagonal.
Its oscillation near the diagonal gains one power of spherical
distance, independently of the smoothing and translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def speedShift (n ρ : ℝ) (a z : Point 2) (u : ℝ) (q : Point 2) :=
  speedTest n ρ (q + a) z u

structure WindowBound (n : ℝ) where
  R : ℝ
  δ : ℝ
  K : ℝ
  radius_one : 1 ≤ R
  gap : 0 < δ
  small : δ ≤ 1/4
  positive : 0 ≤ K
  active : ∀ a : Point 2, ‖a‖ ≤ δ → ∀ q, Cap.window n (q+a) ≠ 0 → δ ≤ ‖q‖ ∧ ‖q‖ ≤ R
  uniform : ∀ p ∈ tube (R + 2), |speedAt n p| ≤ K ∧
      ∀ y ∈ tube (R + 2), |speedAt n p - speedAt n y| ≤ K * dist p y

theorem window_bound (n : ℝ) : Nonempty (WindowBound n) := by
  obtain ⟨R, hR, δ, hd, he, hh⟩ := shifted_window n
  obtain ⟨K, hK, hk⟩ := speed_lipschitz n (R + 2)
  exact ⟨R, δ, K, hR, hd, he, hK, hh, hk⟩

namespace WindowBound

variable {n ρ u : ℝ} {a q z : Point 2} (H : WindowBound n)

theorem support (ha : ‖a‖ ≤ H.δ) (hq : speedShift n ρ a z u q ≠ 0) :
    H.δ ≤ ‖q‖ ∧ ‖q‖ ≤ H.R :=
  H.active _ ha _ fun h => hq (by rw [speedShift, speedTest, h, zero_mul])

theorem tube_mem (ha : ‖a‖ ≤ H.δ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ H.R + 1) (h : dist q z ≤ 1/4) :
    ((q+a,z),u,ρ) ∈ tube (H.R + 2) := by
  have he : dist (q+a) z ≤ 1/2 := by
    have hh : dist (q+a) q = ‖a‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    exact (dist_triangle _ q _).trans (by linarith only [hh, ha, H.small, h])
  refine ⟨⟨⟨?_, ?_⟩, hu, hρ⟩, he⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hl := norm_le_norm_add_norm_sub z (q+a)
    rw [← dist_eq_norm, dist_comm] at hl
    linarith only [hl, he, hz]
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith only [hz]

theorem center_bound (ha : ‖a‖ ≤ H.δ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (z : Point 2) :
    |speedShift n ρ a z u z| ≤ H.K := by
  by_cases h : speedShift n ρ a z u z = 0
  · rw [h, abs_zero]
    exact H.positive
  have he : ‖z‖ ≤ H.R + 1 := (H.support ha h).2.trans (le_add_of_nonneg_right zero_le_one)
  exact (H.uniform _ (H.tube_mem (q := z) ha hu hρ he (by simp))).1

theorem near_bound (ha : ‖a‖ ≤ H.δ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : dist q z ≤ 1/4) :
    |speedShift n ρ a z u q - speedShift n ρ a z u z| ≤
      H.K * (1 + (H.R + 1)^2) * √(chord q z) := by
  have he : ‖q‖ ≤ H.R ∨ ‖z‖ ≤ H.R ∨
      (speedShift n ρ a z u q = 0 ∧ speedShift n ρ a z u z = 0) := by
    by_cases hq : speedShift n ρ a z u q = 0
    · by_cases hz : speedShift n ρ a z u z = 0
      · exact .inr (.inr ⟨hq, hz⟩)
      exact .inr (.inl (H.support ha hz).2)
    exact .inl (H.support ha hq).2
  rcases or_assoc.mpr he with he | he
  · have hb : ‖q‖ ≤ H.R + 1 ∧ ‖z‖ ≤ H.R + 1 := by
      have h₁ := norm_le_norm_add_norm_sub q z
      have h₂ := norm_le_norm_add_norm_sub z q
      rw [← dist_eq_norm] at h₁
      rw [← dist_eq_norm, dist_comm] at h₂
      rcases he with hq | hz <;> constructor <;> linarith
    have ht := (H.uniform _ (H.tube_mem ha hu hρ hb.2 h)).2 _
      (H.tube_mem (q := z) ha hu hρ hb.2 (by simp))
    have hd : dist (((q+a,z),u,ρ) : Parameters) ((z+a,z),u,ρ) = dist q z := by
      simp [Prod.dist_eq, dist_add_right]
    rw [hd] at ht
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (near_chord hb.1 hb.2) H.positive)
  · rw [he.1, he.2, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg H.positive (by positivity)) (Real.sqrt_nonneg _)

end WindowBound


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
