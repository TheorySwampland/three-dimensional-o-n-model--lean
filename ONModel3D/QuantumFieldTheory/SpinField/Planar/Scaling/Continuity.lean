module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Continuous probe normalization on the positive mesh. A lower bound
on the spacing gives a common summable weight for every spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical OrderedPhase Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace BoundedContinuousFunction

private theorem weight_le {a b : Spacing} (h : a ≤ b) (x : Site) :
    sampleWeight (inverseMesh b) x ≤ sampleWeight (inverseMesh a) x := by
  by_cases hx : x = 0
  · simp [sampleWeight, hx]
  have hp : 0 < ‖samplePoint (inverseMesh a) x‖ :=
    norm_pos_iff.mpr fun he => hx (samplePoint_injective _ (he.trans (samplePoint_zero _).symm))
  have he (c : Spacing) : samplePoint (inverseMesh c) x =
      c.val • (fun i => (x i : ℝ) : Point 2) := samplePoint_inverseMesh c x
  rw [sampleWeight, sampleWeight, Function.update_of_ne hx, Function.update_of_ne hx]
  apply pow_le_pow_left₀ (by positivity) (inv_anti₀ hp _) _
  rw [he, he, norm_smul_of_nonneg a.property.le, norm_smul_of_nonneg b.property.le]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Continuity in the spacing and in the spin configuration, for each
fixed test, including tests without compact support. -/
theorem continuous_raw_eval {S : LatticeFamily} (hS : IsRawField S) (f : SpinTest 2) :
    Continuous (fun u : Spacing × SpinConfiguration 2 => S u.1 u.2 f) := by
  let F (u : Spacing × SpinConfiguration 2) (x : Site) :=
    ⟪f (samplePoint (inverseMesh u.1) x), (u.2 x).val⟫_ℝ
  have he (u : Spacing × SpinConfiguration 2) : S u.1 u.2 f = u.1.val ^ 3 * ∑' x, F u x := by
    rw [← tsum_mul_left]
    simpa only [F, samplePoint_inverseMesh, mul_one] using ((hS u.1).2 u.2 f).tsum_eq.symm
  simp_rw [he]
  apply ((continuous_subtypeVal.comp continuous_fst).pow 3).mul
  refine continuous_iff_continuousAt.mpr fun u => ?_
  let a : Spacing := ⟨u.1.val / 2, half_pos u.1.property⟩
  refine tendsto_tsum_of_dominated_convergence (f := F) (g := F u)
    ((summable_sampleWeight (inverseMesh a)).mul_right (sampleSeminorm 2 f)) ?_ ?_
  · intro x
    have hc : Continuous (fun v : Spacing × SpinConfiguration 2 =>
        samplePoint (inverseMesh v.1) x) := by
      simp_rw [samplePoint_inverseMesh]
      exact continuous_pi fun _ => (continuous_subtypeVal.comp continuous_fst).mul continuous_const
    exact ((f.continuous.comp hc).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))).tendsto _
  · have hl : a < u.1 := half_lt_self u.1.property
    filter_upwards [(continuous_fst.tendsto u).eventually_const_lt hl] with v hv x
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere, mul_one]
    exact (norm_sample_le _ x f).trans
      (mul_le_mul_of_nonneg_right (weight_le hv.le x) (apply_nonneg _ f))

/-- The standard deviation is continuous even at the coarse spacings
where the test may vanish on the entire sampled lattice. -/
theorem continuous_probeNorm (ν : ProbabilityMeasure (SpinConfiguration 2))
    {S : LatticeFamily} (hS : IsRawField S) (p : RealTest) : Continuous (probeNorm ν S p) := by
  let F (a : Spacing) (σ : SpinConfiguration 2) := (S a σ (componentTest 0 p)) ^ 2
  have hc : Continuous (Function.uncurry F) := (continuous_raw_eval hS _).pow 2
  have : LocallyCompactSpace Spacing := isOpen_Ioi.locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := ν.toMeasure) hc isCompact_univ
  rw [Measure.restrict_univ] at hi
  exact hi.sqrt

/-- Every bounded continuous observation of a single evaluation varies
continuously wherever the probe has strictly positive variance. -/
theorem continuousAt_eval_law (ν : ProbabilityMeasure (SpinConfiguration 2))
    {S : LatticeFamily} (hS : IsRawField S) (p : RealTest) (f : SpinTest 2) (g : ℝ →ᵇ ℝ)
    {a : Spacing} (ha : 0 < probeNorm ν S p a) :
    ContinuousAt (fun b => ∫ ω, g (ω f) ∂(law ν S (probeUnit ν S p) b).toMeasure) a := by
  let F (u : Spacing × ℝ) (σ : SpinConfiguration 2) := g (u.2 * S u.1 σ f)
  have hc : Continuous (Function.uncurry F) :=
    g.continuous.comp (continuous_fst.snd.mul ((continuous_raw_eval hS f).comp
      (continuous_fst.fst.prodMk continuous_snd)))
  have : LocallyCompactSpace Spacing := isOpen_Ioi.locallyCompactSpace
  have hi := continuous_parametric_integral_of_continuous (μ := ν.toMeasure) hc isCompact_univ
  rw [Measure.restrict_univ] at hi
  have hu : ContinuousAt (fun b => (probeUnit ν S p b).val) a := by
    have h := (continuous_probeNorm ν hS p).continuousAt (x := a)
    refine (h.inv₀ ha.ne').congr ?_
    filter_upwards [h.tendsto.eventually_const_lt ha] with b hb
    simp only [probeUnit, dite_eq_left hb, Pi.inv_apply]
  refine (hi.continuousAt.comp (continuousAt_id.prodMk hu)).congr ?_
  filter_upwards with b
  have hm : Measurable fun σ => (probeUnit ν S p b).val • S b σ :=
    (continuous_const_smul _).measurable.comp (hS b).1
  have hg : Continuous (fun ω : Field 2 => g (ω f)) :=
    g.continuous.comp (continuous_eval_const f)
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
