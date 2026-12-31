module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Law
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Positivity

/-! A single series in the parameter and the activity.
The coefficient of degree one determines the response in the
activity variable without any separate derivative argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Multi

open scoped NNReal ENNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Series (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  terms : FormalMultilinearSeries ℝ (ℝ × E) G
  zero : terms 0 = 0
  cost : ∃ C > (0:ℝ), ∀ n, ‖terms n‖ ≤ C^n

namespace Series

variable (s : Series E G)

def run (t : ℝ) (x : E) := s.terms.sum (t,x)

theorem radius : 0 < s.terms.radius := by
  obtain ⟨C,hC,h⟩ := s.cost
  let r : ℝ≥0 := ⟨C⁻¹,(inv_pos.mpr hC).le⟩
  have hr : 0 < r := inv_pos.mpr hC
  refine (ENNReal.coe_pos.mpr hr).trans_le (s.terms.le_radius_of_bound 1 fun n => ?_)
  refine (mul_le_mul_of_nonneg_right (h n) (by positivity : 0 ≤ (r:ℝ)^n)).trans_eq ?_
  rw [← mul_pow,show (r:ℝ) = C⁻¹ by rfl,mul_inv_cancel₀ hC.ne',one_pow]

theorem passive (hz : ∀ n t, s.terms n (fun _ => (t,0)) = 0) (t : ℝ) :
    s.run t 0 = 0 := by
  simp only [run,FormalMultilinearSeries.sum,hz,tsum_zero]

variable [CompleteSpace G]

theorem expansion : HasFPowerSeriesAt (Function.uncurry s.run) s.terms 0 :=
  (s.terms.hasFPowerSeriesOnBall s.radius).hasFPowerSeriesAt

theorem base : s.run 0 0 = 0 := by
  have hh := s.expansion.coeff_zero 0
  rw [s.zero] at hh
  exact hh.symm

theorem error {J : E → G} (hJ : ∀ x, s.terms 1 (fun _ => (0,x)) = J x) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0:E), ‖s.run 0 x - J x‖ ≤ C*‖x‖*‖x‖ := by
  obtain ⟨C,_,h⟩ := s.expansion.isBigO_image_sub_norm_mul_norm_sub.exists_pos
  have ht : Tendsto (fun x : E => (((0:ℝ),x),(0:ℝ × E))) (𝓝 0) (𝓝 (0,0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  refine ⟨C,?_⟩
  filter_upwards [ht.eventually h.bound] with x hx
  change ‖s.run 0 x - s.run 0 0 - s.terms 1 (fun _ => (0,x) - 0)‖ ≤
    C * ‖‖(((0:ℝ),x),(0:ℝ × E)) - (0,0)‖ * ‖((0:ℝ),x) - 0‖‖ at hx
  have hz (u : E) : ‖(((0:ℝ),u),(0:ℝ × E)) - (0,0)‖ = ‖u‖ := by
    rw [show ((0:ℝ × E),(0:ℝ × E)) = 0 from rfl,sub_zero,Prod.norm_def,norm_zero,
      max_eq_left (norm_nonneg _),Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  rw [s.base,sub_zero,hz,sub_zero,hJ,norm_mul,norm_norm,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _),norm_norm,← mul_assoc] at hx
  exact hx

end Series
end Multi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
