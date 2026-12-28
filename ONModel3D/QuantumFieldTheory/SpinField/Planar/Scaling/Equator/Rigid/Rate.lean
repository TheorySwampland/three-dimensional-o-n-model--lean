module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A common inverse-square majorant for all positive axis readings
of all probe laws. The constants are chosen before the realizing
sequence and before the physical distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Threshold Set
open Harmonic.Pair (axisPoint axis_ne)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η r : ℝ}

theorem continuousOn_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : 0 < r) :
    ContinuousOn (fun P => line P r) (clusterLaws ν S p) :=
  Magnetic.continuousOn_kernel hν hS hp ![0, 0]
    (Matrix.injective_pair_iff_ne.mpr (axis_ne hr))

private theorem grid_price (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ, 1 ≤ j → j ≤ k → ∀ z : ℝ, 0 ≤ z →
      ((j : ℝ) / k) ^ 2 * (z * axial ν j) ≤ C * (z * axial ν k) := by
  obtain ⟨_, C, _, hc, hh⟩ := hg.powers
  refine ⟨C, hc, fun j k hj hk z hz => ?_⟩
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (hj.trans hk)
  have hr : 1 ≤ (k : ℝ) / j := (one_le_div hj').mpr (Nat.cast_le.mpr hk)
  have he := Real.rpow_le_rpow_of_exponent_le hr (show 3 / 2 - η ≤ 2 by linarith [hg.gap])
  rw [Real.rpow_two] at he
  have hu := (hh j k hj hk).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc.le) (axial_nonneg hν k))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hz) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem Growth.uniform_line (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ P ∈ clusterLaws ν S p, ∀ t : ℝ, 0 < t →
      t ^ 2 * line P t ≤ B * (1 + t ^ 2) := by
  obtain ⟨C, hc, hh⟩ := grid_price hg hν
  obtain ⟨A, hA⟩ := (clusterLaws_compact hν hS hp).bddAbove_image (continuousOn_line hν hS hp one_pos)
  let B := max 1 (max A (C * A))
  have hb : 0 < B := one_pos.trans_le (le_max_left _ _)
  refine ⟨B, hb, fun P hP t ht => ?_⟩
  have hu : line P 1 ≤ A := hA (mem_image_of_mem _ hP)
  rcases le_total 1 t with hi | hi
  · rw [mul_comm]
    exact mul_le_mul ((line_order hν hS hp hP one_pos hi).2.trans
      (hu.trans ((le_max_left _ _).trans (le_max_right _ _))))
      (le_add_of_nonneg_left one_pos.le) (sq_nonneg _) hb.le
  obtain ⟨n, hn, hv, hl⟩ := Law.reciprocal_cluster hν hS hp hP
  let j := fun i => ⌊t * (n i : ℝ)⌋₊
  have ht' : Tendsto (fun i => (j i : ℝ) / n i) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hv)
  have h₁ := tendsto_axial hν hS hp hn hv hl (m := j) ht ht'
  have h₂ := tendsto_axial hν hS hp hn hv hl (m := n) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hn i)).ne').symm)
  have h₃ : t ^ 2 * (2 * line P t) ≤ C * (2 * line P 1) := by
    apply le_of_tendsto_of_tendsto ((ht'.pow 2).mul h₁) (h₂.const_mul C)
    filter_upwards [((tendsto_nat_floor_mul_atTop _ ht).comp hv).eventually_ge_atTop 1]
      with i hj
    exact hh _ _ hj (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hi)) _
      (sq_nonneg _)
  have h₄ : t ^ 2 * line P t ≤ C * line P 1 := by linarith only [h₃]
  refine (h₄.trans (mul_le_mul_of_nonneg_left hu hc.le)).trans ?_
  exact ((le_max_right A (C * A)).trans (le_max_right 1 _)).trans
    (le_mul_of_one_le_right hb.le (le_add_of_nonneg_right (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
