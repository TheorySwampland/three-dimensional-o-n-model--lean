module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior

/-! # From zero-field current matching to finite-volume screening -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem combine {x y A B C U V m : ℝ}
    (h₁ : |x-y| ≤ A * (C / m)) (h₂ : |y| ≤ B / U * V)
    (hu : 0 < U) (hv : 0 ≤ V) (hm : 0 ≤ m) :
    |x| ≤ max B (A*C) * (V / U + 1 / m) := by
  have hh := abs_add_le (x-y) y
  rw [sub_add_cancel] at hh
  refine hh.trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_add, add_comm (A * _), show B / U * V = B * (V / U) by ring,
    show A * (C / m) = (A*C) * (1/m) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem Matching.localEstimate (h : Matching ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : Grid.Local ν := by
  obtain ⟨d,C,hC,hc⟩ := h
  obtain ⟨B,hB,hb⟩ := Dose.odd_bound hν ht d hC
  obtain ⟨A,hA,ha⟩ := Positive.exterior_bound ht
  refine ⟨max B (A*C), hB.trans_le (le_max_left ..), ?_⟩
  intro M hM
  have hg : Tendsto (fun r : ℕ => M*r) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega : 0 < M)) tendsto_id
  filter_upwards [eventually_gt_atTop 0, hc M hM, hb, hg.eventually ha]
    with r hr hcur hpoly hpred R hR o t ht' w hw hsup y hy hz i
  obtain ⟨P,hP,ho,he⟩ := hcur i
  have h₀ : 128*r ≤ M*r := Nat.mul_le_mul_right _ hM
  have hsmall : move y (box (128*r)) ⊆ move y (box (8*(M*r))) :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))
  have h₂ := hpoly R o t ht' w hw hsup y (hsmall.trans hy)
    (fun _ hh => hz _ (hsmall hh)) P hP ho
  have h₁ : |Grid.read o t w y (Flow.J r i - P.eval)| ≤ A * (C / (M:ℝ)^12) :=
    (hpred R hR o t ht' w hw hsup y hy hz _
      ((Flow.J_continuous r i).sub P.continuous) (P.residual_depends i _ (by omega))).trans
      (mul_le_mul_of_nonneg_left he hA.le)
  rw [Grid.read_sub (Flow.J_continuous r i) P.continuous] at h₁
  exact combine h₁ h₂ (Report.unit_pos hν hr)
    (Finset.sum_nonneg fun i _ => Grid.response_nonneg o ht'.le w i) (by positivity)

theorem Matching.pressure (h : Matching ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : Pressure.Small ν :=
  (h.localEstimate hν ht).pressure hν ht

theorem MirrorMatching.pressure (h : MirrorMatching ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hJ : Screen.Flow.Bounds ν) : Pressure.Small ν :=
  (h.matching hν ht hJ).pressure hν ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
