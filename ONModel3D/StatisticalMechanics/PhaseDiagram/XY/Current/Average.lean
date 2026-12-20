/-
The pointwise argument follows Lua Viana Reis and Oliver Butterley,
mathlib4 PR 42078, Mathlib/Dynamics/BirkhoffSum/Pointwise.lean
at 4fadb5c384a70029e0ea8a0d7497e88403fe3864 (Apache 2.0).
Copyright (c) 2025 Lua Viana Reis. All rights reserved.
Here the maximal theorem is applied to a restricted measure and the
two time directions are identified on the invariant σ-algebra.
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Integrable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Tactic.Linarith

/-! The two time averages of a rooted arrow have the same limit even
when the successor map on roots is not ergodic. On each invariant event
the limit retains the integral of the original observable. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory MeasurableSpace
open scoped Topology

variable {α : Type*} {f : α → α} {g : α → ℝ}

private def unboundedSums (f : α → α) (g : α → ℝ) : Set α :=
  {x | ∀ b : ℝ, ∃ n : ℕ, b < birkhoffSum f g n x}

private theorem unboundedSums_invariant :
    f ⁻¹' unboundedSums f g = unboundedSums f g := by
  ext x
  simp only [Set.mem_preimage,unboundedSums,Set.mem_ofPred_eq]
  constructor
  · intro h b
    obtain ⟨n,hn⟩ := h (b - g x)
    exact ⟨n + 1, by rw [birkhoffSum_succ_apply']; linarith⟩
  · intro h b
    obtain ⟨n,hn⟩ := h (max 0 (g x + b))
    obtain ⟨hp,hb⟩ := max_lt_iff.mp hn
    cases n with
    | zero => simp at hp
    | succ n =>
      rw [birkhoffSum_succ_apply'] at hb
      exact ⟨n, by linarith⟩

variable [MeasurableSpace α] {μ : Measure α}

private theorem measurable_unboundedSums (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet[invariants f] (unboundedSums f g) := by
  refine ⟨?_,unboundedSums_invariant⟩
  have he : unboundedSums f g =
      ⋂ k : ℕ, ⋃ n : ℕ, {x | (k : ℝ) < birkhoffSum f g n x} := by
    ext x
    simp only [unboundedSums,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion]
    constructor
    · exact fun h k => h k
    · intro h b
      obtain ⟨k,hk⟩ := exists_nat_gt b
      obtain ⟨n,hn⟩ := h k
      exact ⟨n,hk.trans hn⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (measurable_birkhoffSum hf hg)

private theorem integral_unboundedSums_nonneg (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) (hm : Measurable g) :
    0 ≤ ∫ x in unboundedSums f g, g x ∂μ := by
  have hs := measurable_unboundedSums hf.measurable hm
  have hr := hf.restrict_preimage hs.1
  rw [hs.2] at hr
  have h := setIntegral_birkhoffSumSup_nonneg _ hr hg.restrict
  have hsub : unboundedSums f g ⊆ {x | 0 < birkhoffSumSup f g x} := by
    intro x hx
    obtain ⟨n,hn⟩ := hx 0
    change 0 < birkhoffSumSup f g x
    rw [birkhoffSumSup,lt_iSup_iff]
    exact ⟨n,EReal.coe_pos.mpr hn⟩
  rw [Measure.restrict_restrict' hs.1,Set.inter_eq_self_of_subset_right hsub] at h
  exact h

variable [IsFiniteMeasure μ]

private theorem ae_average_lt (hf : MeasurePreserving f μ μ) (hg : Integrable g μ)
    (hm : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, birkhoffAverage ℝ f g n x < μ[g | invariants f] x + ε := by
  let u := μ[g | invariants f]
  have hu : Measurable[invariants f] u := stronglyMeasurable_condExp.measurable
  have hi : Integrable u μ := integrable_condExp
  have hc : u ∘ f = u := comp_eq_of_measurable_invariants hu
  let v := g - u - fun _ => ε / 2
  have hv : Integrable v μ := (hg.sub hi).sub (integrable_const _)
  have hm' : Measurable v :=
    (hm.sub (hu.mono (invariants_le f) le_rfl)).sub measurable_const
  have hz : μ (unboundedSums f v) = 0 := by
    have hs := measurable_unboundedSums hf.measurable hm'
    have h := integral_unboundedSums_nonneg hf hv hm'
    unfold v at h
    rw [integral_sub' (hg.sub hi).restrict (integrable_const _),
      integral_sub' hg.restrict hi.restrict,setIntegral_const,smul_eq_mul] at h
    have hu' : (∫ x in unboundedSums f v, u x ∂μ) =
        ∫ x in unboundedSums f v, g x ∂μ := setIntegral_condExp (invariants_le f) hg hs
    rw [hu',sub_self] at h
    by_contra hne
    have hp : 0 < μ.real (unboundedSums f v) :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    exact (sub_neg.mpr (mul_pos hp (half_pos hε))).not_ge h
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  simp only [unboundedSums,Set.mem_ofPred_eq,not_forall,not_exists,not_lt] at hx
  obtain ⟨b,hb⟩ := hx
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat b).eventually_lt_const (half_pos hε),
    eventually_ne_atTop 0] with n hn hn0
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hav : birkhoffAverage ℝ f v n x < ε / 2 := by
    refine lt_of_le_of_lt ?_ hn
    rw [birkhoffAverage,smul_eq_mul,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
  rw [show v = g - u - fun _ => ε / 2 from rfl,birkhoffAverage_sub_apply,
    birkhoffAverage_sub_apply,birkhoffAverage_apply_of_comp_eq ℝ hc hne,
    birkhoffAverage_const ℝ f _ hne] at hav
  change birkhoffAverage ℝ f g n x < u x + ε
  linarith

private theorem ae_average_measurable (hf : MeasurePreserving f μ μ) (hg : Integrable g μ)
    (hm : Measurable g) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | invariants f] x)) := by
  have habs (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, dist (birkhoffAverage ℝ f g n x) (μ[g | invariants f] x) < ε := by
    filter_upwards [ae_average_lt hf hg hm hε,ae_average_lt hf hg.neg hm.neg hε,
      condExp_neg (μ := μ) g (invariants f)] with x hx hy he
    filter_upwards [hx,hy] with n hn hn'
    rw [birkhoffAverage_neg_apply,he,Pi.neg_apply] at hn'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have h := ae_all_iff.mpr fun k : ℕ => habs (1 / (k + 1 : ℝ)) (by positivity)
  filter_upwards [h] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact (hx k).mono fun _ hn => hn.trans hk

/-- Pointwise convergence on a finite measure space, with the invariant conditional
expectation as a specific representative of the limit. -/
theorem ae_tendsto_birkhoffAverage (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | invariants f] x)) := by
  have he := hg.aemeasurable.ae_eq_mk
  have h := ae_average_measurable hf (hg.congr he) hg.aemeasurable.measurable_mk
  have ha := ae_all_iff.mpr (hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ he)
  filter_upwards [h,ha,condExp_congr_ae (m := invariants f) he] with x hx hax hcx
  rw [hcx]
  exact hx.congr' (Eventually.of_forall fun n => (hax n).symm)

private theorem invariants_inverse (e : α ≃ᵐ α) : invariants e.symm = invariants e := by
  have h (t : α ≃ᵐ α) : invariants t ≤ invariants t.symm := by
    intro s hs
    refine ⟨hs.1,?_⟩
    have he := congrArg (fun u : Set α => t.symm ⁻¹' u) hs.2
    simpa only [← Set.preimage_comp,t.self_comp_symm,Set.preimage_id] using he.symm
  exact le_antisymm (h e.symm) (h e)

/-- On the same full-measure set, the past and future averages both converge to
the conditional expectation on the successor-invariant σ-algebra. -/
theorem ae_tendsto_birkhoffAverage_both {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ e g · x) atTop (𝓝 (μ[g | invariants e] x)) ∧
      Tendsto (birkhoffAverage ℝ e.symm g · x) atTop (𝓝 (μ[g | invariants e] x)) := by
  have h := ae_tendsto_birkhoffAverage (MeasurePreserving.symm e he) hg
  rw [invariants_inverse e] at h
  exact (ae_tendsto_birkhoffAverage he hg).and h

/-- Restricting to an invariant event commutes with replacing the reading by
any almost everywhere orbit limit on that event. -/
theorem setIntegral_eq_of_tendsto_birkhoffAverage (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) {s : Set α} (hs : MeasurableSet s) (hfs : f ⁻¹' s = s)
    {u : α → ℝ} (hu : ∀ᵐ x ∂μ.restrict s, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (u x))) :
    ∫ x in s, g x ∂μ = ∫ x in s, u x ∂μ := by
  rw [← setIntegral_condExp (invariants_le f) hg ⟨hs,hfs⟩]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_tendsto_birkhoffAverage hf hg),hu] with x hx hy
  exact tendsto_nhds_unique hx hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
