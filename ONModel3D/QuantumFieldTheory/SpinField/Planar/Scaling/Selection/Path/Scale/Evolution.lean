module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Stationary
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage to the limit in the integral equations. The choice of
intermediate weight is arbitrary at positive weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Reserve

open Set MeasureTheory Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {z : ∀ r, T r} {C R : ℝ}
    {u v : ℝ → E} {a r s t : ℝ}

theorem response_bound (J : Reserve A z C R) (hc : 0 ≤ C) (hr : r ∈ Ioc (-1 : ℝ) 1)
    (hs : s ∈ Ioo (-1) r) {x : T s} (hx : x ∈ closedBall (z s) R) :
    ‖A.response r s x‖ ≤ C / (r - s) * R + C / (r - s) := by
  have hz : z s ∈ closedBall (z s) R := mem_closedBall_self ((dist_nonneg (x := x) (y := z s)).trans
    (mem_closedBall.mp hx))
  exact (norm_le_norm_sub_add _ (A.response r s (z s))).trans (add_le_add
    ((J.loss hr hs hx hz).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx)
      (div_nonneg hc (sub_nonneg.mpr hs.2.le)))) (J.size r hr s hs))

variable [∀ r, CompleteSpace (T r)] (J : Reserve A z C R)
    (hv : Travel v u) (hs : Small a C R) (hl : Travel.length u < a)

include J hv hs hl

theorem equation (hr : r ∈ Ioc (0 : ℝ) 1) (hp : s ∈ Ioo 0 r) (ht : t ∈ Icc (0 : ℝ) 1) :
    limit A z u a r t = z r +
      ∫ y in (0 : ℝ)..t, A.response r s (limit A z u a s y) (u y) := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le.trans hr.2⟩
  have hr' : r ∈ Ioc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.trans hr.1, hr.2⟩
  have hp' : s ∈ Ioo (-1 : ℝ) r := ⟨neg_one_lt_zero.trans hp.1, hp.2⟩
  let F (n : ℕ) (y : ℝ) := A.response r s (iterate A z u a n s y) (u y)
  let G (y : ℝ) := A.response r s (limit A z u a s y) (u y)
  let B := C / (r - s) * R + C / (r - s)
  have hi : Tendsto (fun n => ∫ y in (0 : ℝ)..t, F n y) atTop
      (𝓝 (∫ y in (0 : ℝ)..t, G y)) := by
    have ht' : uIoc 0 t ⊆ Icc (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one]
      exact uIoc_subset_uIcc.trans (prefix_subset ht)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun y => B * ‖u y‖) ?_ ?_ ((hv.integrable.norm.const_mul B).mono_set (prefix_subset ht)) ?_
    · refine Eventually.of_forall fun n => ?_
      exact (integrable_prefix hv ht ((J.approx hv hs n).piece.response hv
        (target hv hs hl hs' ht n) hp.2 hr.2)).def'.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun y hy => ?_
      exact ContinuousLinearMap.le_of_opNorm_le_of_le _
        (J.response_bound hs.constant.le hr' hp' ((J.approx hv hs n).piece.close
          (target hv hs hl hs' (ht' hy) n))) le_rfl
    · refine Eventually.of_forall fun y hy => ?_
      have hc := (J.derivative _ hr' _ hp' _ (J.close hv hs hl hs' (ht' hy))).1.continuousAt
      exact ((ContinuousLinearMap.apply ℝ (T r) (u y)).continuous.tendsto _).comp
        (hc.tendsto.comp (J.tendsto hv hs hl hs' (ht' hy)))
  have hlim := (J.tendsto hv hs hl hr ht).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hlim
  exact (tendsto_const_nhds.add hi).congr fun n =>
    ((J.approx hv hs n).piece.step_eq hv (target hv hs hl hs' ht n) hp.2 hr.2).symm

theorem solves (b : E) :
    A.Solves u (limit A z u a)
      (fun t => b + ∫ y in (0 : ℝ)..t, A.feedback (limit A z u a 1 y) (u y)) := by
  obtain ⟨B, hb⟩ := J.bounded
  refine ⟨fun _ hr => J.continuous hv hs hl hr, ⟨R + B, ?_⟩,
    fun r hr t ht => J.inside r hr (J.close hv hs hl hr ht), ?_, ?_⟩
  · intro r hr t ht
    exact (norm_le_norm_sub_add _ (z r)).trans
      (add_le_add (mem_closedBall_iff_norm.mp (J.close hv hs hl hr ht)) (hb r hr))
  · intro r hr s hp t ht
    rw [J.start hv hs hl hr]
    exact J.equation hv hs hl hr hp ht
  intro t _
  rw [intervalIntegral.integral_same, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Reserve
