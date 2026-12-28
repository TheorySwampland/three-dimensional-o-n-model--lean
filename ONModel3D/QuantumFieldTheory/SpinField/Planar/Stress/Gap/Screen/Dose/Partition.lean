module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Spin
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition

/-!
# Controlling a partition ratio by the final magnetization
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open Stiffness.Slab (act continuous_act)
open LayerBridge.Capacity (mean_sub_le_log_partition log_partition_sub_le)

variable {E : Type} [Fintype E] (u v : E → ↥Ω) (L : E → ℝ) (H G : Site → ℝ)

private theorem cost (R : Site → ℝ) :
    LeeYang.mean (act (N := 2) 0 u v L (fun i => R i.val))
      (fun σ => act 0 u v L (fun i => G i.val) σ - act 0 u v L (fun i => H i.val) σ) =
      ∑ i, (G i.val - H i.val) * m (graphWeight u v L) R i := by
  have he : (fun σ : Pattern 2 Ω =>
      act 0 u v L (fun i => G i.val) σ - act 0 u v L (fun i => H i.val) σ) =
      LeeYang.projection (N := 2) (fun i : ↥Ω => G i.val - H i.val) 0 := by
    funext σ
    simp only [act, add_sub_add_left_eq_sub, LeeYang.projection, sub_mul, Finset.sum_sub_distrib]
  rw [he, FixedCenter.Four.Column.mean_projection (continuous_act _ _ _ _ _)]
  simp only [FixedCenter.Four.Column.mag, m_eq]

theorem log_Z_le :
    Real.log (Z (graphWeight u v L) G) - Real.log (Z (graphWeight u v L) H) ≤
      ∑ i, (G i.val - H i.val) * m (graphWeight u v L) G i := by
  rw [Z_eq, Z_eq, ← cost]
  exact log_partition_sub_le (continuous_act _ _ _ _ _) (continuous_act _ _ _ _ _)

theorem le_log_Z :
    (∑ i, (G i.val - H i.val) * m (graphWeight u v L) H i) ≤
      Real.log (Z (graphWeight u v L) G) - Real.log (Z (graphWeight u v L) H) := by
  rw [Z_eq, Z_eq, ← cost]
  exact mean_sub_le_log_partition (continuous_act _ _ _ _ _) (continuous_act _ _ _ _ _)

variable {L H G}

theorem Z_mono (hL : 0 ≤ L) (hH : 0 ≤ H) (h : H ≤ G) :
    Z (graphWeight u v L) H ≤ Z (graphWeight u v L) G := by
  rw [← Real.log_le_log_iff (Z_pos u v L H) (Z_pos u v L G), ← sub_nonneg]
  exact (Finset.sum_nonneg fun i _ => mul_nonneg
    (sub_nonneg.mpr (h i.val)) (m_nonneg u v hL hH i)).trans (le_log_Z u v L H G)

theorem comparison {C : ℝ}
    (h : (∑ i, (G i.val - H i.val) * m (graphWeight u v L) G i) ≤ C) :
    Z (graphWeight u v L) G ≤ Real.exp C * Z (graphWeight u v L) H := by
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((log_Z_le u v L H G).trans h))
  rwa [Real.exp_log (Z_pos ..), Real.exp_add, Real.exp_log (Z_pos ..)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
