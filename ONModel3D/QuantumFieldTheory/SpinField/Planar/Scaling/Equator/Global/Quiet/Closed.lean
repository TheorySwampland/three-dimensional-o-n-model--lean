module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Existence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Profile
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! The limit field can be approximated using a metrizable profile.
Only the table levels are extracted in a fixed compact interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set TopologicalSpace
open scoped Topology

variable {M : ℕ → ℝ → ℝ} {T L w : ℕ → ℝ} {D : ℝ}

/-- The bound is common to all quiet limits. A fixed prior table
can be read at late times even if the bound on the final table has
a much later threshold than the angular transport. -/
theorem Bounded.limits (hb : Bounded M) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i : ℕ => L i - D * i) atTop atTop) :
    ∃ A : ℝ, ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (q : ℝ), Tendsto k atTop atTop →
      Tendsto t atTop atTop → (∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i) →
      Window.Flat (M ∘ k) (L ∘ k) t q → q ∈ Icc (-A) A := by
  obtain ⟨B, hB⟩ := hb.uniform ht
  refine ⟨B + 1, fun k t q hk htt hlate hw => ?_⟩
  have hread := ht.reading hr hk hlate hw 0 1 zero_lt_one
  obtain ⟨j, hj, hb'⟩ := (hread.and hB).exists
  obtain ⟨i, hi, hbi⟩ := (hj.and (htt.eventually hb')).exists
  rw [add_zero, abs_sub_comm] at hi
  exact ⟨by linarith only [(abs_lt.mp hi).1, (abs_le.mp hbi).1],
    by linarith only [(abs_lt.mp hi).2, (abs_le.mp hbi).2]⟩

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
  {Y : ℝ → X} {K : Set X} {z : X → Z}

/-- No uniform rate of convergence of the field laws is needed. -/
theorem centres_closed (hc : Trajectory Y K) (hz : Continuous z)
    (hi : Function.Injective z) (hb : Bounded M) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i : ℕ => L i - D * i) atTop atTop) :
    IsClosed (centres Y M T L) := by
  let := metrizableSpaceMetric Z
  obtain ⟨B, hB⟩ := hb.limits ht hr
  refine isClosed_of_closure_subset ?_
  intro P hP
  have hv := image_closure_subset_closure_image hz (mem_image_of_mem _ hP)
  obtain ⟨ε, _, hε, hεt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hchoose (i : ℕ) : ∃ k ≥ i, ∃ t ≥ (i : ℝ), ∃ q ∈ Icc (-B) B,
      T k + 2 * L k ≤ t ∧ dist (z (Y t)) (z P) < ε i ∧
        ∀ u : ℝ, |u - t| ≤ L k → |M k u - q| < ε i := by
    obtain ⟨_, ⟨Q, ⟨k, t, q, hk, htt, hl, hw, hQ⟩, rfl⟩, hx⟩ :=
      Metric.mem_closure_iff.mp hv _ (half_pos (hε i))
    have hy := Metric.tendsto_nhds.mp ((hz.tendsto Q).comp hQ) _ (half_pos (hε i))
    obtain ⟨j, hki, hti, hlj, hyj, hflat⟩ := ((hk.eventually_ge_atTop i).and
      ((htt.eventually_ge_atTop (i : ℝ)).and (hl.and (hy.and (hw _ (hε i)))))).exists
    refine ⟨k j, hki, t j, hti, q, hB k t q hk htt hl hw, hlj, ?_, hflat⟩
    rw [dist_comm] at hx
    exact (dist_triangle _ (z Q) _).trans_lt ((add_lt_add hyj hx).trans_eq (add_halves _))
  choose k hk t htt q hq hl hy hw using hchoose
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have htime : Tendsto t atTop atTop :=
    tendsto_atTop_mono htt tendsto_natCast_atTop_atTop
  have hlim : Tendsto (z ∘ Y ∘ t) atTop (𝓝 (z P)) := by
    refine Metric.tendsto_nhds.mpr fun r h => ?_
    filter_upwards [hεt.eventually_lt_const h] with i he
    exact (hy i).trans he
  obtain ⟨v, _, j, hj, hjq⟩ := isCompact_Icc.tendsto_subseq hq
  have hj' := hj.tendsto_atTop
  refine ⟨k ∘ j, t ∘ j, v, hkt.comp hj', htime.comp hj', Eventually.of_forall
    (fun i => hl (j i)), ?_, (hc.lift hz hi htime hlim).comp hj'⟩
  intro r hur
  filter_upwards [(hεt.comp hj').eventually_lt_const (half_pos hur),
    Metric.tendsto_nhds.mp hjq _ (half_pos hur)] with i he hd u hu
  rw [Real.dist_eq] at hd
  exact (abs_sub_le _ (q (j i)) _).trans_lt
    ((add_lt_add ((hw (j i) u hu).trans he) hd).trans_eq (add_halves r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
