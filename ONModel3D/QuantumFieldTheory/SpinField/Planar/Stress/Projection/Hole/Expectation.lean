module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Aligned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Uniform control of a block-field prediction

The aligned exterior maximizes every real character, including its
phase choice. The pinned partition ratio compares the aligned
expectation to the free one. Both bounds are independent of the field
strength and of the subset of the small box carrying that field.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

theorem soft_wall_le (ht : 0 ≤ t) (hB : B ⊆ D) (u : Circle) (σ : SpinConfiguration 2) :
    gibbsAverage D (soft t B u) σ ≤ ∫ τ, soft t B 1 τ ∂(XY.plusLaw betaChi D).toMeasure := by
  apply soft_le _ ht u
  intro p z
  rw [readings, XY.plusLaw, readings, integral_updateLaw, integral_updateLaw]
  exact XY.resample_charge_le NonGaussian.Threshold.betaChi_pos.le le_rfl hB p z σ

theorem free_soft_le (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hB : B ⊆ D) (u : Circle) :
    (∫ σ, soft t B u σ ∂(XY.freeLaw betaChi D).toMeasure) ≤
      ∫ σ, soft t B 1 σ ∂ν.toMeasure := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact soft_le (XY.readings_le_free_cluster NonGaussian.Threshold.betaChi_pos.le
    le_rfl hB eventually_subset_box (XY.freeState_cluster betaChi)) ht u

theorem wall_bound (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C)
    (hC : 0 < C) (hs : 0 < s) (hB : B ⊆ box s) (u : Circle) (σ : SpinConfiguration 2) :
    |gibbsAverage (box (4*s-1)) (soft t B u) σ| ≤ C * ∫ τ, soft t B 1 τ ∂ν.toMeasure := by
  have hn : 0 ≤ gibbsAverage (box (4*s-1)) (soft t B u) σ :=
    integral_nonneg fun _ => (soft_pos _ _ _ _).le
  have hh := cube_aligned hc hC hs (soft_continuous t B 1)
    ((soft_dependsOn t B 1).mono (Finset.coe_subset.mpr hB))
  simp only [abs_of_pos (soft_pos _ _ _ _)] at hh
  have hv := free_soft_le hν ht (hB.trans (Critical.Cut.box_subset
    (show s ≤ 4*s by omega))) 1
  rw [XY.freeLaw, ContactGrid.aligned_exterior] at hv
  rw [abs_of_nonneg hn]
  refine (soft_wall_le ht (hB.trans (Critical.Cut.box_subset (by omega))) u σ).trans ?_
  exact hh.trans (mul_le_mul_of_nonneg_left hv hC.le)

theorem soft_rotation (hν : IsFreeBoundaryState betaChi ν)
    (t : ℝ) (B : Finset Site) (u : Circle) :
    (∫ σ, soft t B u σ ∂ν.toMeasure) = ∫ σ, soft t B 1 σ ∂ν.toMeasure := by
  have hm := (NonGaussian.Threshold.reflected hν).2.1 (XY.spinMul u)
  have he := integral_map hm.aemeasurable (soft_continuous t B u).aestronglyMeasurable
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (.of_forall fun σ => ?_))
  have eq (i : Site) :
      XY.point (Critical.rotate (XY.spinMul u) σ i) = u * XY.point (σ i) :=
    XY.point_rotate u (σ i)
  simp only [soft, source, eq, mul_div_cancel_left, div_one]

private theorem within {x : Site} (hB : B ⊆ move x D) :
    ∃ B' : Finset Site, B' ⊆ D ∧ B = move x B' := by
  let B' := D.filter fun i => x+i ∈ B
  refine ⟨B', Finset.filter_subset _ _, ?_⟩
  ext y
  obtain ⟨w, rfl⟩ : ∃ w, y = x+w := ⟨y-x, by abel⟩
  rw [mem_move, show B' = _ from rfl, Finset.mem_filter]
  exact ⟨fun h => ⟨(mem_move _ _).mp (hB h), h⟩, And.right⟩

def scale (C : ℝ) (s r : ℕ) (x y : Site) :=
  1500 * C^2 * Real.sqrt ((s : ℝ) * r) / dist x y

theorem moment_close (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hC : 0 < C) (hc : ∀ s : ℕ, 0 < s →
      Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hB : B ⊆ move x (box s)) (hA : A ⊆ move y (box r))
    (hd : 40 * max (s : ℝ) r ≤ dist x y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : Circle, |moment ν t B A u - L| ≤ scale C s r x y * L := by
  obtain ⟨B', hB', rfl⟩ := within hB
  obtain ⟨A', hA', rfl⟩ := within hA
  let U := ∫ σ, soft t B' 1 σ ∂ν.toMeasure
  let V := ∫ σ, soft t A' 1 σ ∂ν.toMeasure
  have hu : 0 ≤ U := integral_nonneg fun _ => (soft_pos _ _ _ _).le
  have hv : 0 ≤ V := integral_nonneg fun _ => (soft_pos _ _ _ _).le
  refine ⟨U * V, mul_nonneg hu hv, fun u => ?_⟩
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hsep : 4 * (1 + max ((4*s : ℕ) : ℝ) ((4*r : ℕ) : ℝ)) ≤ dist x y := by
    push_cast
    rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hd, hs', le_max_left (s : ℝ) (r : ℝ)]
  have hh := wall_covariance hν (s := 4*s) (r := 4*r) (by omega) (by omega) hsep
    (soft_bounded t B' 1) ((soft_dependsOn _ _ _).mono (Finset.coe_subset.mpr
      (hB'.trans (Critical.Cut.box_subset (by omega)))))
    (soft_bounded t A' u) ((soft_dependsOn _ _ _).mono (Finset.coe_subset.mpr
      (hA'.trans (Critical.Cut.box_subset (by omega)))))
    (wall_bound hν ht (hc s hs) hC hs hB' 1) (wall_bound hν ht (hc r hr) hC hr hA' u)
  rw [soft_rotation hν t A' u] at hh
  simp only [moment, soft_move]
  refine hh.trans ?_
  have hm : Real.sqrt ((1 + ((4*s : ℕ) : ℝ)) * (1 + ((4*r : ℕ) : ℝ))) ≤
      5 * Real.sqrt ((s : ℝ) * r) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    push_cast
    rw [sq, mul_mul_mul_comm (5 : ℝ)]
    exact mul_le_mul (by linarith only [hs']) (by linarith only [hr']) (by positivity)
      (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0 : ℝ) ≤ 300)) dist_nonneg)
    (mul_nonneg (mul_nonneg hC.le hu) (mul_nonneg hC.le hv))).trans_eq ?_
  change _ * (C * U * (C * V)) = _
  unfold scale
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
