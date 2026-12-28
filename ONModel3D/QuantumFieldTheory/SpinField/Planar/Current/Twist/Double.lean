module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Opposite

/-! Two opposite pins in a cycle with 2(n+2) layers compare an
orthogonal cylinder with an aligned cylinder of double the length.
This finite comparison removes the ground-state normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory StatisticalMechanics NonGaussian Threshold
open FixedCenter.Large
open LayerBridge.Twist (pinned pinned_opposite pinned_graph_const quarter)
open LeeYang (prior)

namespace Cycle

theorem opposite_bound (B : Finset Site) (n : ℕ) :
    Charge.cycle (prior ↥B 2) (link B 0) (n+2+n) *
      arcZ n (fixed B 1) (fixed B quarter) ^ 2 ≤
        arcZ (n+2+n) (fixed B 1) (fixed B 1) ^ 2 := by
  let m := n + 2 + n
  let i : Fin (m+2) := opposite n
  let S := plate B (m := m) 0
  let T := plate B i
  have hi : i ≠ 0 := opposite_ne n
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact hi ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hp).2)
  let a := fun p : Fin (m+2) × ↥B => if p.1 = 0 then (1 : Circle) else quarter
  have h := pinned_opposite (Cylinder.first (graph B).left (m+1))
    (Cylinder.second (graph B).right (m+1)) (J := fun _ => betaChi)
    (fun _ => betaChi_pos.le) hd a (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2)
    (fun p hp => ite_eq_right ((Finset.mem_filter.mp hp).2.trans_ne hi))
  change (∫ z, angular B m z ∂PhaseDiagram.XY.product _) * pinned (S ∪ T) (angular B m) a ≤
    pinned S (angular B m) 1 * pinned T (angular B m) (fun _ => quarter) at h
  have he : pinned T (angular B m) (fun _ => quarter) = pinned T (angular B m) 1 :=
    pinned_graph_const T _ _ _ quarter
  rw [he, angular_integral, pinned_pair i hi] at h
  rw [← loop_two, sq]
  exact h.trans_eq (congrArg₂ (· * ·) (pinned_plate (B := B) (m := m) 0 1)
    (pinned_plate (B := B) i 1))

theorem orthogonal_le (R n : ℕ) :
    height (base R) 0 ^ (n+2) * Patch.joint R n 1 ≤ aligned (base R) (n+2+n) := by
  let B := base R
  have hc := Charge.top_pow_le_cycle (K := link B 0)
    (Charge.layerKernel_hermitian betaChi_pos.le _ _) (step_positive B 0) (n+2+n)
  change height B 0 ^ (n+2+n+2) ≤ _ at hc
  rw [show n+2+n+2 = (n+2)*2 by omega, pow_mul] at hc
  have h := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (opposite_bound (base R) n)
  rw [arcZ_orthogonal, arcZ_parallel, ← mul_pow] at h
  have hv := height_pos B 0
  have hs : 0 < scale B := Real.exp_pos _
  have hj := Patch.joint_pos R n 1
  have hp := aligned_pos B (n+2+n)
  have hle := (sq_le_sq₀ (show 0 ≤ height B 0 ^ (n+2) *
      (scale B ^ 2 * Patch.joint R n 1) by positivity)
    (show 0 ≤ scale B ^ 2 * aligned B (n+2+n) by positivity)).mp h
  rw [mul_left_comm] at hle
  exact le_of_mul_le_mul_left hle (pow_pos hs 2)

end Cycle

theorem aligned_extend (B : Finset Site) (N d : ℕ) :
    aligned B (2 * N + d) ≤ height B 0 ^ d * aligned B (2 * N) := by
  rw [← shifted_zero]
  exact shifted_le B 0 N d

theorem end_cost_le {R : ℕ} (hR : 16 ≤ R) :
    endCost R ≤ 110592 * standardCurvature (R / 8) := by
  let B := base R
  let n := 2 * (R / 2)
  let d := n + 2 + n - 2 * R
  have hd : n + 2 + n = 2 * R + d := by unfold d n; omega
  have hm : n + 2 = d + span R := by unfold d n span; omega
  have hj := Patch.joint_le (n := n) hR (by unfold n; omega)
  rw [joint_aligned] at hj
  have h := Cycle.orthogonal_le R n
  rw [hd, hm, pow_add, mul_assoc] at h
  have hv := height_pos B 0
  have hc := le_of_mul_le_mul_left (h.trans (aligned_extend B R d)) (pow_pos hv d)
  have hu := mul_le_mul_of_nonneg_left hj (pow_pos hv (span R)).le
  rw [mul_left_comm] at hu
  have hg := hu.trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  have hl := Real.log_le_log (mul_pos (pow_pos hv _) (aligned_pos _ _)) hg
  rw [Real.log_mul (pow_pos hv _).ne' (aligned_pos _ _).ne', Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (aligned_pos _ _).ne', Real.log_exp] at hl
  change Real.log (aligned B n) + span R * Real.log (height B 0) -
    Real.log (aligned B (2 * R)) ≤ _
  linarith only [hl]

theorem end_comparison : EndComparison :=
  ⟨110592, by norm_num, fun _ hR => end_cost_le hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
