module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Joint
import Mathlib.Tactic.Positivity

/-! Project the analytic map into a family indexed by all
admissible kernels without changing the common radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Acceleration.Bundle (Sheet get repeatAlong)
open Letter.Period.Magnetic.Recovery.Local
variable {t C : ℝ} {n k : ℕ}

variable {ι : Type} {speed : ℝ} [CompleteSpace F]
set_option maxHeartbeats 650000


omit [CompleteSpace F] in
theorem cover {f : ι → ℝ → E → F} {u : ℝ × E → Sheet ι F}
    (hu : AnalyticAt ℝ u 0) (he : ∀ᶠ y in 𝓝 (0:ℝ × E), ∀ i, u y i = f i y.1 y.2) :
    Nonempty (Scalar.Cover f) := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hb := ENNReal.coe_pos.mp hr
  obtain ⟨C,hC,hh⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hb hr'
  let P (i : ι) (n : ℕ) :=
    (get (fun _ : ι => F) i).compContinuousMultilinearMap (p n)
  refine ⟨⟨P,(r:ℝ)⁻¹,C,by positivity,hC,fun i n => ?_,?_⟩⟩
  · rw [inv_pow,← div_eq_mul_inv]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Bundle.get_norm i)).trans (hh n))
  filter_upwards [hp.eventually_hasSum,he] with y hy hf i
  rw [zero_add] at hy
  rw [← hf i]
  exact hy.mapL (get (fun _ : ι => F) i)

theorem analytic_apply (f : ℝ × E → Sheet ℕ F) (ha : AnalyticAt ℝ f 0) (speed : ℝ) :
    AnalyticAt ℝ (fun x : ℝ × E => evaluate F (speed*x.1) (f x)) 0 := by
  let L := speed • ContinuousLinearMap.fst ℝ ℝ E
  have hl : AnalyticAt ℝ (evaluate F) (L 0) := by rw [map_zero]; exact analytic
  exact ((ContinuousLinearMap.id ℝ (Sheet ℕ F →L[ℝ] F)).analyticAt_bilinear _).comp
    ((hl.comp (L.analyticAt 0)).prod ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
