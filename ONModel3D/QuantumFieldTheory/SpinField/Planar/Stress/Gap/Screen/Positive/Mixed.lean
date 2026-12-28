module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Soft

/-! A mixed-pressure bound uniform in the two pinning strengths on the finite annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open Twist (graphWeight)

variable {Ω : Finset Site} {E : Type} [Fintype E]
    {R : ℕ} {t ε C : ℝ} {w : Site → ℝ}

theorem transfer_eq (x y : E → ↥Ω) (J : E → ℝ) (a b d : Site → ℝ) :
    cross (graphWeight x y J) (a+b) d b =
      Plane.transfer x y J (values Ω a) (values Ω b) (values Ω d) := by
  simp only [cross, U_eq, Plane.transfer]
  rfl

theorem mixed (x y : E → ↥Ω) {J : E → ℝ} {a b d : Site → ℝ}
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    let F := graphWeight x y J
    Dose.Z F (a+d+b) * Dose.Z F a ≤
      Real.exp (Real.pi/2 * (Real.exp (2 * cross F (a+d+b) (a+d) b) *
        cross F (a+d+b) d b)) * Dose.Z F (a+d) * Dose.Z F (a+b) := by
  dsimp only
  rw [Z_graph, Z_graph, Z_graph, Z_graph, cross_eq, transfer_eq]
  exact Plane.mixed x y hJ (values_nonneg ha) (values_nonneg hb) (values_nonneg hd)

theorem Z_pos (o : ↥(Pressure.volume R)) (H : Site → ℝ) :
    0 < Dose.Z (W o) H := Dose.Z_pos (first o) (last o) _ _

theorem soft (o : ↥(Pressure.volume R)) (hR : 0 < R) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hc : cross (W o) (u R t + v R t + w) (v R t+w) (u R t) ≤ C)
    (hε : 0 ≤ ε) (hs : cross (W o) (u R t + v R t + w) (v R t) (u R t) ≤ ε) :
    let S := region (Pressure.volume R) (Pressure.inner R)
    let T := region (Pressure.volume R) (Pressure.seam R)
    let F := Pressure.source o w
    Pressure.soft F (S ∪ T) t * (∫ z, F z ∂XY.product ↥(Pressure.volume R)) ≤
      Real.exp (Real.pi/2 * (Real.exp (2*C) * ε)) *
        Pressure.soft F S t * Pressure.soft F T t := by
  dsimp only
  have he : u R t + v R t + w = w + v R t + u R t := by abel
  rw [he, add_comm (v R t) w] at hc
  rw [he] at hs
  rw [soft_both o hR, soft_inner, soft_seam, mul_right_comm _ (Dose.Z _ (w + u R t))]
  refine (mixed (first o) (last o) (W_nonneg R) hw
    (u_nonneg R ht) (v_nonneg R ht)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (Z_pos _ _).le) (Z_pos _ _).le
  exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hc zero_le_two)) hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive
end
