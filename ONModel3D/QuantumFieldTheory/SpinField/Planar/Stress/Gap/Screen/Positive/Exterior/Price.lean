module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CouplingOrder

/-! Recovering the deleted couplings increases the longitudinal source partition ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Critical.AxialComparison (compare_endpoints)
open Twist (graphWeight)

variable {Ω : Finset Site} {E : Type} [Fintype E]
    (x y : E → ↥Ω) {J J' : E → ℝ} {a b : Site → ℝ}

private theorem slope (J : E → ℝ) (a : Site → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (Dose.Z (graphWeight x y J) (s • a)))
      (∑ i : ↥Ω, a i.val * Dose.m (graphWeight x y J) (t • a) i) t := by
  have he (s : ℝ) : values Ω (s • a) = 0 + s • values Ω a := by
    rw [zero_add]
    rfl
  have hm (i : ↥Ω) : Dose.m (graphWeight x y J) (t • a) i =
      Plane.M x y J (values Ω (t • a)) 0 0 i := by
    rw [Dose.m_eq, Plane.M, Plane.action_zero]
    rfl

  simp only [Z_graph, hm]
  have hd := Plane.projection_mean x y J (values Ω (t • a)) 0 (values Ω a) 0
  change HasDerivAt _ (∑ i, values Ω a i * Plane.M x y J (values Ω (t • a)) 0 0 i) _
  rw [← hd]
  simp only [he, Plane.Z, Plane.action_shiftX]
  exact LeeYang.log_partition_deriv (Plane.continuous_action _ _ _ _ _)
    (LeeYang.continuous_projection _ _) _

theorem parallel_mono (hJ : 0 ≤ J) (h : J ≤ J') (ha : 0 ≤ a) :
    Dose.Z (graphWeight x y J) a / Dose.Z (graphWeight x y J) 0 ≤
      Dose.Z (graphWeight x y J') a / Dose.Z (graphWeight x y J') 0 := by
  have hm := compare_endpoints (fun t => (slope x y J' a t).sub (slope x y J a t)) (by
    intro t ht
    refine sub_nonneg.mpr (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i.val))
    exact Dose.m_mono x y hJ h (smul_nonneg ht.1 ha) le_rfl i)
  simp only [Pi.sub_apply, zero_smul, one_smul] at hm
  rw [← Real.log_le_log_iff
    (div_pos (Dose.Z_pos ..) (Dose.Z_pos ..)) (div_pos (Dose.Z_pos ..) (Dose.Z_pos ..)),
    Real.log_div (Dose.Z_pos ..).ne' (Dose.Z_pos ..).ne',
    Real.log_div (Dose.Z_pos ..).ne' (Dose.Z_pos ..).ne']
  linarith

def price (F : (↥Ω → Circle) → ℝ) (a b : Site → ℝ) : ℝ :=
  (∫ z, tilt F a b z ∂XY.product ↥Ω) / ∫ z, F z ∂XY.product ↥Ω

theorem price_pos (J : E → ℝ) (a b : Site → ℝ) :
    0 < price (graphWeight x y J) a b := by
  rw [price, Z_tilt]
  exact div_pos (Plane.Z_pos ..) (Twist.total_pos (Twist.continuous_graphWeight ..)
    (Twist.graphWeight_pos _ _ _))

theorem price_le {C : ℝ} (hJ : 0 ≤ J) (h : J ≤ J') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : Dose.Z (graphWeight x y J') (a+b) ≤
      C * ∫ z, tilt (graphWeight x y J') a b z ∂XY.product ↥Ω) :
    price (graphWeight x y J) a b ≤ C * price (graphWeight x y J') a b := by
  have hp : (∫ z, tilt (graphWeight x y J) a b z ∂XY.product ↥Ω) ≤
      Dose.Z (graphWeight x y J) (a+b) := by
    rw [Z_tilt, Z_graph, values_add, ← Plane.turnZ_half]
    exact Plane.turnZ_le x y hJ (values_nonneg ha) (values_nonneg hb) _
  have hn : ∀ L, 0 < ∫ z, graphWeight x y L z ∂XY.product ↥Ω :=
    fun _ => Twist.total_pos (Twist.continuous_graphWeight ..) (Twist.graphWeight_pos _ _ _)
  have he (L : E → ℝ) : Dose.Z (graphWeight x y L) 0 =
      ∫ z, graphWeight x y L z ∂XY.product ↥Ω := by rw [Dose.Z, Dose.weight_zero]
  have hm := parallel_mono x y hJ h (add_nonneg ha hb)
  rw [he, he] at hm
  rw [price, price, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hp (hn _).le).trans
    (hm.trans (div_le_div_of_nonneg_right hC (hn _).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end
