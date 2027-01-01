module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Operator.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bound the diagonal pairing without any density or joint differentiability assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator

open QFTInfra.Foundation (Point)
open MeasureTheory Set Metric Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Fin 7 → Point 2 → X →L[ℝ] ℝ} {K : Point 2 → X} {A : ℝ}

variable [CompleteSpace X]

theorem exchange (hd : Response R) (hk : Kernel K) :
    (∫ x, R 0 x (K x)) = ∫ z, R 6 z (∫ x, ramp x z • K x) := by
  have h := integral_integral_swap (f := fun x z => ramp x z * R 6 z (K x)) (integrable hd hk)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (.of_forall fun x => (hd.recover x (K x)).symm)
  apply integral_congr_ae
  filter_upwards with z
  rw [← (R 6 z).integral_comp_comm (kernel_integrable hk z)]
  simp only [map_smul,smul_eq_mul]

theorem diagonal (hd : Response R) (hk : Kernel K) (h : Estimate R K A) :
    |∫ x, R 0 x (K x)| ≤ 8*A := by
  let g := fun z => R 6 z (∫ x, ramp x z • K x)
  let B := closedBall (0 : Point 2) 1
  have hz (z : Point 2) (hn : z ∉ B) : g z = 0 := by
    have hp : 1 < ‖z‖ := lt_of_not_ge fun h => hn (mem_closedBall_zero_iff.mpr h)
    simp [g,hd.support 6 z hp]
  have hi := norm_setIntegral_le_of_norm_le_const (f := g)
    (show volume B < ⊤ from (isCompact_closedBall _ _).measure_lt_top) (C := A) fun z hm =>
      (Real.norm_eq_abs _).trans_le (h z (mem_closedBall_zero_iff.mp hm))
  have hB : volume.real B = 8 := by
    rw [Measure.real_def,show B = closedBall (0 : Point 2) 1 from rfl,
      Real.volume_pi_closedBall _ zero_le_one]
    norm_num
  rw [Real.norm_eq_abs,setIntegral_eq_integral_of_forall_compl_eq_zero hz,hB,mul_comm A] at hi
  rw [exchange hd hk]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator
end
