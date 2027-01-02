module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Joint
import Mathlib.Tactic.Positivity

/-! All real rays in the unit ball inherit a single positive radius and a common coefficient bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction

open Filter Metric
open scoped Classical Topology NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V I : Type} {C b D γ L s r K : ℝ} {M : ℕ}

set_option maxHeartbeats 900000

open ContinuousLinearMap (smulRight prodMap)

def ray (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : B) :
    ℝ × E →L[ℝ] B × E :=
  (smulRight (ContinuousLinearMap.id ℝ ℝ) v).prodMap (ContinuousLinearMap.id ℝ E)

theorem ray_bound {v : B} (hv : ‖v‖ ≤ 1) (x : ℝ × E) : ‖ray E v x‖ ≤ ‖x‖ := by
  change ‖(x.1 • v,x.2)‖ ≤ ‖x‖
  rw [Prod.norm_def,Prod.norm_def,norm_smul]
  exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) hv) le_rfl

theorem ray_norm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : B} (hv : ‖v‖ ≤ 1) : ‖ray E v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact ray_bound hv x

theorem rays (e : V → B) (he : ∀ v, ‖e v‖ ≤ 1) {f : B × E → F}
    (hf : AnalyticAt ℝ f 0) :
    Nonempty (Cover (fun v t x => f (t • e v,x))) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hb := ENNReal.coe_pos.mp hr
  obtain ⟨A,hA,hh⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hb hr'
  let q (v : V) : FormalMultilinearSeries ℝ (ℝ × E) F :=
    fun n => (p n).compContinuousLinearMap (fun _ => ray E (e v))
  refine ⟨⟨q,(r:ℝ)⁻¹,A,by positivity,hA,fun v n => ?_,?_⟩⟩
  · rw [inv_pow,← div_eq_mul_inv]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) (fun _ _ => ray_norm E (he v)))).trans (hh n))
  obtain ⟨s,hs,hh'⟩ := Metric.mem_nhds_iff.mp hp.eventually_hasSum
  filter_upwards [ball_mem_nhds (0:ℝ × E) hs] with x hx v
  have h := hh' (show ray E (e v) x ∈ ball 0 s from
    mem_ball_zero_iff.mpr ((ray_bound (he v) x).trans_lt (mem_ball_zero_iff.mp hx)))
  change HasSum (fun n => p n (fun _ => ray E (e v) x)) (f (0 + ray E (e v) x)) at h
  rw [zero_add] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction
end
