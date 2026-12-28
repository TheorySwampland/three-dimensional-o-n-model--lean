module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A probe positive at the origin and nonnegative everywhere has
a uniform lower average on every centered odd grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open QFTInfra.Foundation Critical StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {f : RealTest} {r a : ℝ} {l : ℕ}

theorem neighborhood (hp : 0 < f 0) :
    ∃ r a : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < a ∧ ∀ p : Point 2, ‖p‖ ≤ r → a ≤ f p := by
  obtain ⟨d,hd,hu⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0))
    (f 0/2) (half_pos hp)
  refine ⟨min 1 (d/2),f 0/2,lt_min one_pos (half_pos hd),min_le_left _ _,half_pos hp,?_⟩
  intro p h
  have hh := hu (x := p) (by
    rw [dist_zero_right]
    exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self hd))
  rw [Real.dist_eq,abs_lt] at hh
  linarith only [hh.1]

theorem fraction (hr : 0 < r) (hl : 1 ≤ l) :
    (r/3)^3 * (box l).card ≤ ((box ⌊r*l⌋₊).card:ℝ) := by
  simp only [box_card,Nat.cast_pow,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have hu := Nat.lt_floor_add_one (r*l)
  have hm : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌊r*l⌋₊]

theorem mass (hp : 0 < f 0) (hn : ∀ p, 0 ≤ f p) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ l : ℕ, 1 ≤ l →
      b * (box l).card ≤ ∑ x ∈ box l, f (point l x) := by
  obtain ⟨r,a,hr,hu,ha,h⟩ := neighborhood hp
  refine ⟨min 1 (a*(r/3)^3),lt_min one_pos (by positivity),min_le_left _ _,?_⟩
  intro l hl
  let k := ⌊r*l⌋₊
  have hk : (k:ℝ) ≤ r*l := Nat.floor_le (by positivity)
  have hkl : k ≤ l := Nat.cast_le.mp
    (hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu))
  calc
    _ ≤ a * ((r/3)^3 * (box l).card) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    _ ≤ a * (box k).card := mul_le_mul_of_nonneg_left (fraction hr hl) ha.le
    _ = ∑ _ ∈ box k, a := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ box k, f (point l x) := by
      refine Finset.sum_le_sum fun x hx => h _ ?_
      rw [norm_point,div_le_iff₀ (Nat.cast_pos.mpr (width_pos _))]
      exact (mem_box_norm.mp hx).trans (hk.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (by unfold width; omega)) hr.le))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Cut.box_subset hkl) (fun _ _ _ => hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
