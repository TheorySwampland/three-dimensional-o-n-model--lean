module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Common
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Varying centers under weak convergence

The maximum change over the compact tail of the positions is a fixed
bounded continuous test. Its limiting expectation decreases to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open scoped BoundedContinuousFunction

theorem moving {E T : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace T] {μ : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    {x : ℕ → T} {a : T} (hμ : Tendsto μ atTop (𝓝 Q)) (hx : Tendsto x atTop (𝓝 a))
    {F : T → E → ℝ} (hF : Continuous (fun p : E × T => F p.2 p.1))
    {C : ℝ} (hC : ∀ t ω, ‖F t ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, F (x n) ω ∂(μ n).toMeasure) atTop (𝓝 (∫ ω, F a ω ∂Q.toMeasure)) := by
  let D (ω : E) (t : T) := ‖F t ω - F a ω‖
  have hc (t : T) : Continuous (F t) := hF.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous ↿D := (hF.sub ((hc a).comp continuous_fst)).norm
  let K (i : ℕ) := insert a (Set.range fun n => x (n+i))
  have hk (i) : IsCompact (K i) := (hx.comp (tendsto_add_atTop_nat i)).isCompact_insert_range
  let U (i : ℕ) (ω : E) := sSup (D ω '' K i)
  have hu (i) : Continuous (U i) := (hk i).continuous_sSup hd
  have hm (i ω) : ∃ y ∈ K i, U i ω = D ω y := by
    obtain ⟨y,hy,he,_⟩ := (hk i).exists_sSup_image_eq_and_ge (Set.insert_nonempty _ _)
      (show Continuous (D ω) from hd.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨y,hy,he⟩
  have hb (i ω) : ‖U i ω‖ ≤ C + C := by
    obtain ⟨y,_,he⟩ := hm i ω
    rw [he]
    unfold D
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add (hC _ _) (hC _ _))
  let V (i) : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (U i) (hu i) _ (hb i)
  have ht : Tendsto (fun i => ∫ ω, V i ω ∂Q.toMeasure) atTop (𝓝 0) := by
    have hh (ω : E) : Tendsto (fun i => V i ω) atTop (𝓝 0) := by
      have hl : Tendsto (fun i => D ω (x i)) atTop (𝓝 0) := by
        have hω : Continuous (D ω) := hd.comp (continuous_const.prodMk continuous_id)
        simpa [D,Function.comp_def] using (hω.tendsto a).comp hx
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_lt_const hε)
      filter_upwards [eventually_ge_atTop N] with i hi
      change dist (U i ω) 0 < ε
      obtain ⟨y,hy,he⟩ := hm i ω
      rw [he,dist_zero_right]
      rcases hy with rfl|⟨n,rfl⟩
      · simpa [D] using hε
      unfold D
      rw [norm_norm]
      exact hN _ (hi.trans (Nat.le_add_left _ n))
    have h := tendsto_integral_of_dominated_convergence (F := fun i ω => V i ω)
      (f := fun _ => 0) (fun _ => C+C) (fun i => (V i).continuous.aestronglyMeasurable)
      (integrable_const (μ := Q.toMeasure) (C+C)) (fun i => ae_of_all _ (hb i)) (ae_of_all _ hh)
    rwa [integral_zero] at h
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  let Y (t) := BoundedContinuousFunction.ofNormedAddCommGroup (F t) (hc t) C (hC t)
  refine tendsto_sub_nhds_zero_iff.mp (show Tendsto (fun n =>
    (∫ ω, F (x n) ω ∂(μ n).toMeasure) - ∫ ω, F a ω ∂Q.toMeasure) atTop (𝓝 0) from ?_)
  have he : Tendsto (fun n => (∫ ω, F (x n) ω ∂(μ n).toMeasure) -
      ∫ ω, F a ω ∂(μ n).toMeasure) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨i,hi⟩ := (ht.eventually_lt_const hε).exists
    filter_upwards [eventually_ge_atTop i,(hw (V i)).eventually_lt_const hi] with n hn hn'
    have hi' (t) : Integrable (F t) (μ n).toMeasure := (Y t).integrable _
    rw [dist_zero_right,← integral_sub (hi' (x n)) (hi' a)]
    refine (norm_integral_le_of_norm_le ((V i).integrable _) ?_).trans_lt hn'
    filter_upwards with ω
    exact le_csSup ((hk i).bddAbove_image (show Continuous (D ω) from
      hd.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (Set.mem_image_of_mem _ (show x n ∈ K i from Or.inr ⟨n-i,congrArg x (Nat.sub_add_cancel hn)⟩))
  have hx' : Tendsto (fun n => ∫ ω, F a ω ∂(μ n).toMeasure) atTop
      (𝓝 (∫ ω, F a ω ∂Q.toMeasure)) := hw (Y a)
  simpa only [sub_add_sub_cancel,zero_add] using he.add (tendsto_sub_nhds_zero_iff.mpr hx')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint
