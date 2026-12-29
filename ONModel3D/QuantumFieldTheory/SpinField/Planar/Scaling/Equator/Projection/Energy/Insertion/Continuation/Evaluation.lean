module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Quotient

/-! On an open connected set, evaluation at an interior complex
point is uniformly approximable on bounded analytic functions by
linear combinations of evaluations on any short real interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Continuation

open Complex Filter Metric Set
open scoped BoundedContinuousFunction Topology

variable {U : Set ℂ} {z : ℂ}

theorem bounded {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    {F : ℂ → ι →ᵇ ℂ} (ho : IsOpen U)
    (hd : ∀ i, DifferentiableOn ℂ (fun w => F w i) U)
    (hb : ∀ i w, w ∈ U → ‖F w i‖ ≤ 1) :
    DifferentiableOn ℂ F U := by
  intro x hx
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let f (i : ι) (w : ℂ) := F w i
  have hs (i) : DifferentiableOn ℂ (dslope (f i) x) (ball x r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds x hr)).mpr ((hd i).mono hu)
  have hn (i) (w : ℂ) (hw : w ∈ ball x r) : ‖dslope (f i) x w‖ ≤ 2/r := by
    apply Complex.norm_dslope_le_div_of_mapsTo_ball ((hd i).mono hu) _ hw
    intro v hv
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hb i v (hu hv)) (hb i x hx)).trans_eq
      (by norm_num))
  let d : ι →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => dslope (f i) x x) (2/r) (fun i => hn i x (mem_ball_self hr))
  suffices HasDerivAt F d x from this.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun w => (2/r+2/r)/r * dist w x) (𝓝[≠] x) (𝓝 0) := by
    simpa using ((continuous_id.dist (continuous_const (y := x))).tendsto x).const_mul
      ((2/r+2/r)/r) |>.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),self_mem_nhdsWithin]
    with w hw hne
  rw [dist_eq_norm_sub]
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ (2/r+2/r)/r * dist w x)).mpr
  intro i
  change ‖(w-x)⁻¹ • (f i w - f i x) - dslope (f i) x x‖ ≤ _
  rw [← slope_def_module,← dslope_of_ne _ (show w ≠ x from hne),← dist_eq_norm_sub]
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hs i) _ hw
  intro v hv
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hn i v hv) (hn i x (mem_ball_self hr)))

theorem in_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U) (hz : z ∈ U)
    (hd : DifferentiableOn ℂ F U) :
    F z ∈ (Submodule.span ℂ (Set.range fun t : {t : ℝ // (t:ℂ) ∈ U} =>
      F (t.val:ℂ))).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range fun t : {t : ℝ // (t:ℂ) ∈ U} => F (t.val:ℂ))
  let T := S.topologicalClosure
  have : IsClosed (T : Set E) := isClosed_closure
  let q : E →L[ℂ] E ⧸ T := ⟨T.mkQ,T.continuous_mkQ⟩
  have ha := (q.differentiable.comp_differentiableOn hd).analyticOnNhd ho
  change F z ∈ T
  apply (Submodule.Quotient.mk_eq_zero T).mp
  refine ha.eqOn_zero_of_preconnected_of_frequently_eq_zero hc h₀ ?_ hz
  have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact eventually_mem_nhdsWithin.mono fun t h => ofReal_ne_zero.mpr (ne_of_gt h)
  intro h
  obtain ⟨t,hne,ht⟩ := ((ht.eventually h).and ((ht.mono_right nhdsWithin_le_nhds).eventually_mem
    (ho.mem_nhds h₀))).exists
  apply hne
  exact (Submodule.Quotient.mk_eq_zero T).mpr
    (S.le_topologicalClosure (Submodule.subset_span ⟨⟨t,ht⟩,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Continuation
