module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! Convert orthogonally tilted circle integrals to finite spin fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Twist (graphWeight)
open FixedCenter.Large.Plane (re_points im_points)

variable {Ω : Finset Site} {E : Type} [Fintype E]

def values (Ω : Finset Site) (a : Site → ℝ) (i : ↥Ω) : ℝ := a i.val

theorem values_add (Ω : Finset Site) (a b : Site → ℝ) :
    values Ω (a+b) = values Ω a + values Ω b := rfl

theorem values_nonneg {a : Site → ℝ} (ha : 0 ≤ a) : 0 ≤ values Ω a :=
  fun i => ha i.val

variable (x y : E → ↥Ω) (J : E → ℝ) (a b : Site → ℝ)

theorem weight_spin (σ : Pattern 2 Ω) :
    tilt (graphWeight x y J) a b (XY.points _ σ) =
      Real.exp (Plane.action x y J (values Ω a) (values Ω b) σ) := by
  simp only [tilt, Pi.mul_apply, Dose.weight_points, Plane.action, Real.exp_add, im_points,
    LeeYang.projection, values]
  rfl

theorem Z_tilt :
    (∫ z, tilt (graphWeight x y J) a b z ∂XY.product ↥Ω) =
      Plane.Z x y J (values Ω a) (values Ω b) := by
  rw [← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  exact integral_congr_ae (.of_forall (weight_spin x y J a b))

theorem Z_graph :
    Dose.Z (graphWeight x y J) a = Plane.Z x y J (values Ω a) 0 := by
  rw [Dose.Z_eq, Plane.Z, Plane.action_zero]
  rfl

theorem average_tilt (F : (↥Ω → Circle) → ℝ) :
    Twist.average (tilt (graphWeight x y J) a b) F =
      LeeYang.mean (Plane.action x y J (values Ω a) (values Ω b)) (fun σ => F (XY.points _ σ)) := by
  rw [Twist.average, Z_tilt, LeeYang.mean,
    ← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  simp only [weight_spin]
  rfl

theorem cross_eq :
    cross (graphWeight x y J) (a+b) a b =
      Angle.cross x y J (values Ω a) (values Ω b) := by
  simp only [cross, U, Angle.cross, Susceptibility.Ray.T, Dose.K_eq, Finset.mul_sum,
    values, mul_assoc]
  rfl

theorem partition_cost {J : E → ℝ} {a b : Site → ℝ}
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Dose.Z (graphWeight x y J) (a+b) ≤
      Real.exp (2 * cross (graphWeight x y J) (a+b) a b) *
        ∫ z, tilt (graphWeight x y J) a b z ∂XY.product ↥Ω := by
  rw [Z_graph, Z_tilt, cross_eq, values_add]
  exact Plane.Z_le x y hJ (values_nonneg ha) (values_nonneg hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
