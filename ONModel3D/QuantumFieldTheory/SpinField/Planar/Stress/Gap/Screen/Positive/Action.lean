module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Limit
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The finite graph with simultaneous longitudinal and transverse fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

def action (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (σ : V → Spin 2) : ℝ :=
  Slab.act (N := 2) 0 x y J a σ + LeeYang.projection b 1 σ

def Z (x y : E → V) (J : E → ℝ) (a b : V → ℝ) : ℝ :=
  LeeYang.partition (action x y J a b)

def M (x y : E → V) (J : E → ℝ) (a b : V → ℝ) (k : Fin 2) (i : V) : ℝ :=
  LeeYang.mean (action x y J a b) (fun σ => (σ i).val k)

variable (x y : E → V) (J : E → ℝ) (a b : V → ℝ)

theorem continuous_action : Continuous (action x y J a b) :=
  (Slab.continuous_act _ _ _ _ _).add (LeeYang.continuous_projection b _)

theorem Z_pos : 0 < Z x y J a b := LeeYang.partition_pos (continuous_action _ _ _ _ _)

theorem action_zero : action x y J a 0 = Slab.act (N := 2) 0 x y J a := by
  funext σ
  simp [action, LeeYang.projection]

theorem action_add :
    action x y J (a + b) 0 = fun σ =>
      Slab.act (N := 2) 0 x y J a σ + LeeYang.projection b 0 σ := by
  rw [action_zero]
  funext σ
  simp only [Slab.act, LeeYang.projection, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, add_assoc]

variable {J a b}

theorem Z_le (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Z x y J (a+b) 0 ≤ Real.exp (2 * Angle.cross x y J a b) * Z x y J a b := by
  rw [Z, action_add]
  exact Angle.jointZ_le hJ ha hb

omit [Fintype V] in
theorem continuous_coord (k : Fin 2) (i : V) :
    Continuous (fun σ : V → Spin 2 => (σ i).val k) :=
  (EuclideanSpace.proj k).continuous.comp (continuous_apply i).subtypeVal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
