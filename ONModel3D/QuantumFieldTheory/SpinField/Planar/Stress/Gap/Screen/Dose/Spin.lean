module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-!
# The spin representation of a tilted angular graph
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open Stiffness.Slab (act kernel)
open FixedCenter.Large.Plane (re_points im_points)

variable {E : Type} [Fintype E] (u v : E → ↥Ω) (L : E → ℝ) (H : Site → ℝ)

theorem weight_points (σ : Pattern 2 Ω) :
    weight (graphWeight u v L) H (XY.points ↥Ω σ) =
      Real.exp (act (N := 2) 0 u v L (fun i => H i.val) σ) := by
  simp only [weight, Pi.mul_apply, Pressure.field, graphWeight, act,
    LayerBridge.Capacity.exchange, LeeYang.projection, XY.inner_eq, re_points, Real.exp_add]
  rfl

theorem Z_eq :
    Z (graphWeight u v L) H =
      LeeYang.partition (act (N := 2) 0 u v L (fun i => H i.val)) := by
  rw [Z, ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  exact integral_congr_ae (.of_forall (weight_points u v L H))

theorem Z_pos : 0 < Z (graphWeight u v L) H := by
  rw [Z_eq]
  exact LeeYang.partition_pos (Stiffness.Slab.continuous_act _ _ _ _ _)

theorem average_eq (F : (↥Ω → Circle) → ℝ) :
    Twist.average (weight (graphWeight u v L) H) F =
      LeeYang.mean (act (N := 2) 0 u v L (fun i => H i.val))
        (fun σ => F (XY.points ↥Ω σ)) := by
  rw [Twist.average, ← Z, Z_eq, LeeYang.mean,
    ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  simp only [weight_points]

theorem m_eq (i : ↥Ω) :
    m (graphWeight u v L) H i =
      LeeYang.mean (act (N := 2) 0 u v L (fun j => H j.val)) (fun σ => (σ i).val 0) := by
  rw [m, average_eq]
  simp only [re_points]

theorem K_eq (i j : ↥Ω) :
    K (graphWeight u v L) H i j =
      kernel (N := 2) 0 1 u v L (fun k => H k.val) i j := by
  rw [K, average_eq, kernel]
  simp only [im_points]

theorem ward (i : ↥Ω) :
    m (graphWeight u v L) H i =
      ∑ j, H j.val * K (graphWeight u v L) H i j := by
  simp only [m_eq, K_eq]
  exact Stiffness.Slab.kernel_ward (by decide) i

variable {L H} {G : Site → ℝ}

theorem K_nonneg (hL : 0 ≤ L) (H : Site → ℝ) (i j : ↥Ω) :
    0 ≤ K (graphWeight u v L) H i j := by
  rw [K_eq]
  exact Stiffness.Slab.kernel_nonneg (by decide) hL i j

theorem K_anti (hL : 0 ≤ L) (hH : 0 ≤ H) (h : H ≤ G) (i j : ↥Ω) :
    K (graphWeight u v L) G i j ≤ K (graphWeight u v L) H i j := by
  rw [K_eq, K_eq]
  exact Stiffness.Slab.kernel_anti (N := 2) (i := 0) (j := 1) (u := u) (v := v)
    (J := L) (h := fun k => H k.val) (h' := fun k => G k.val)
    (by decide) (by decide) (by decide) hL
    (fun x => hH x.val) (fun x => h x.val) i j

theorem m_nonneg (hL : 0 ≤ L) (hH : 0 ≤ H) (i : ↥Ω) :
    0 ≤ m (graphWeight u v L) H i := by
  rw [ward]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hH j.val) (K_nonneg u v hL H i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
