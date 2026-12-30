module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Window
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound for variation of the annular cutoff. It
holds across both transition regions at every truncation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

private theorem transition_bound :
    ∃ K > (0 : ℝ), ∀ x y, |smoothTransition x - smoothTransition y| ≤ K * |x - y| := by
  have hc : ContDiffOn ℝ 1 smoothTransition (Icc 0 1) := smoothTransition.contDiff.contDiffOn
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K + 1, by positivity, fun x y => ?_⟩
  let f := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hh := hK.dist_le_mul _ (f x).2 _ (f y).2
  simp only [f, Real.dist_eq, smoothTransition.projIcc] at hh
  exact hh.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Set.abs_projIcc_sub_projIcc zero_le_one) (abs_nonneg _) (by positivity))

private theorem gate_bound {K : ℝ} (hK : 0 < K)
    (ht : ∀ x y, |smoothTransition x - smoothTransition y| ≤ K * |x - y|)
    (n : ℝ) {x y d a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : |x - y| ≤ √d) (ha : x⁻¹ ≤ a) (hb : y⁻¹ ≤ b) :
    |gate n x - gate n y| ≤ K * (2 * swing d * (√a + √b)) := by
  rw [gate, gate, ite_eq_left hx, ite_eq_left hy]
  refine (ht _ _).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  rw [add_sub_add_left_eq_sub]
  exact (log_gap hx hy le_rfl le_rfl hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb))
      (mul_nonneg zero_le_two (swing_nonneg d)))

private theorem product_gap {u v x y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |u * v - x * y| ≤ |u - x| + |v - y| := by
  rw [show u * v - x * y = (u - x) * y + u * (v - y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hy.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy.2)
    (mul_le_of_le_one_left (abs_nonneg _) hu.2)

theorem window_modulus :
    ∃ C > (0 : ℝ), ∀ n : ℝ, ∀ x ≠ 0, ∀ y ≠ 0,
      |window n x - window n y| ≤ C * swing (chord x y) *
        (√(poleCost (chord 0 x)) + √(poleCost (chord 0 y))) := by
  obtain ⟨K, hK, ht⟩ := transition_bound
  have h₁ (x : Point 2) : (chord 0 x / 4)⁻¹ ≤ poleCost (chord 0 x) :=
    le_add_of_nonneg_left (add_nonneg zero_le_one (opposite_nonneg _ _))
  have h₂ (x : Point 2) : (1 - chord 0 x / 4)⁻¹ ≤ poleCost (chord 0 x) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (div_nonneg (chord_mem 0 x).1 (by norm_num))))
  refine ⟨4 * K, by positivity, fun n x hx y hy => ?_⟩
  have hd := chord_quarter (chord_lt x) (chord_lt y)
  have h₃ := gate_bound hK ht n (div_pos (chord_positive hx.symm) (by norm_num))
    (div_pos (chord_positive hy.symm) (by norm_num)) hd (h₁ x) (h₁ y)
  have h₄ := gate_bound hK ht n (by linarith only [chord_lt x] : 0 < 1 - chord 0 x / 4)
    (by linarith only [chord_lt y] : 0 < 1 - chord 0 y / 4)
    (d := chord x y) (by rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hd) (h₂ x) (h₂ y)
  unfold window
  exact (product_gap (gate_range _ _) (gate_range _ _)).trans
    ((add_le_add h₃ h₄).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
