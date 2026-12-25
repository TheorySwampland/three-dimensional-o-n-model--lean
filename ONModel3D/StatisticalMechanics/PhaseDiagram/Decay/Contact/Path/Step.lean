module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Carry

/-! The first-step equation of the chain operators and the uniqueness of its
bounded solutions. One stay is a chain in the graph without edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type}

/-- The graph without edges. -/
def bare (I : Type) : Bridge.Graph I Empty where
  left := Empty.elim
  right := Empty.elim
  coupling := Empty.elim
  nonneg e := e.elim

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

omit [Fintype I] in
theorem bare_jump (a b : I) : (bare I).jump a b = 0 := by
  unfold Bridge.Graph.jump
  exact Fintype.sum_empty _

/-- One stay at `a`. -/
def rest (a : I) (f : (I → ℝ) → ℂ) (q : I → ℝ) : ℂ := carry (bare I) a a f q

theorem Good.rest {f : (I → ℝ) → ℂ} (hf : Good f) (a : I) : Good (rest a f) := hf.carry _ a a

theorem stay_lintegral (a : I) {q : I → ℝ} (hq : Inside q) {φ : (I → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ r, φ r ∂trace (bare I) a a q =
      ∫⁻ t in Set.Ioo 0 (q a), φ (Function.update q a t) := by
  rw [trace_step (bare I) a a hq hφ]
  simp [bare_jump]

theorem stay_eq (a : I) {q : I → ℝ} (hq : Inside q) : trace (bare I) a a q =
    (volume.restrict (Set.Ioo 0 (q a))).map (Function.update q a) := by
  refine Measure.ext fun s hs => ?_
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    stay_lintegral a hq (measurable_one.indicator hs),
    lintegral_map (measurable_one.indicator hs) (measurable_update q)]

theorem rest_eq (a : I) {q : I → ℝ} (hq : Inside q) {f : (I → ℝ) → ℂ} (hf : Good f) :
    rest a f q = ∫ t in Set.Ioo 0 (q a), f (Function.update q a t) := by
  rw [rest, carry, stay_eq a hq, integral_map (measurable_update q).aemeasurable
    hf.measurable.aestronglyMeasurable]

theorem trace_eq (a b : I) {q : I → ℝ} (hq : Inside q) :
    trace g a b q = (if a = b then trace (bare I) a a q else 0) +
      ∑ c, ENNReal.ofReal (g.jump a c) • (trace (bare I) a a q).bind (chain g c b) := by
  refine Measure.ext fun s hs => ?_
  have hm : Measurable (s.indicator (1 : (I → ℝ) → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, trace_step g a b hq hm, add_apply,
    sum_apply]
  congr 1
  · split_ifs
    · rw [← stay_lintegral a hq hm, lintegral_indicator_one hs]
    · rfl
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.bind_apply hs (chain g c b).measurable.aemeasurable,
      stay_lintegral a hq ((chain g c b).measurable_coe hs)]
    refine congrArg _ (lintegral_congr fun t => ?_)
    rw [lintegral_indicator_one hs]
    rfl

/-- The first-step equation. -/
theorem carry_step (a b : I) {q : I → ℝ} (hq : Inside q) {f : (I → ℝ) → ℂ} (hf : Good f) :
    carry g a b f q = (if a = b then rest a f q else 0) +
      ∑ c, (g.jump a c : ℂ) * rest a (carry g c b f) q := by
  have hi := hf.integrable g a b q
  rw [carry, trace_eq g a b hq]
  rw [trace_eq g a b hq] at hi
  have h2 := hi.right_of_add_measure
  rw [integral_add_measure hi.left_of_add_measure h2]
  congr 1
  · split_ifs
    · rfl
    · exact integral_zero_measure _
  · have hc : ∀ c ∈ Finset.univ, Integrable f
        (ENNReal.ofReal (g.jump a c) • (trace (bare I) a a q).bind (chain g c b)) := fun c _ =>
      (integrable_finsetSum_measure.mp h2) c (Finset.mem_univ c)
    rw [integral_finsetSum_measure hc]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (g.jump_nonneg a c), Complex.real_smul]
    congr 1
    have hb : Integrable f ((trace (bare I) a a q).bind (chain g c b)) := ?_
    · rw [Measure.comp_eq_comp_const_apply] at hb ⊢
      rw [Kernel.integral_comp hb, Kernel.const_apply]
      rfl
    obtain ⟨M, hM⟩ := hf.bound
    refine (Measure.integrable_comp_iff hf.measurable.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun r => hf.integrable g c b r, ?_⟩
    have hn : Good fun r => ((‖f r‖ : ℝ) : ℂ) :=
      ⟨Complex.measurable_ofReal.comp hf.measurable.norm, M, fun q h => by simpa using hM q h⟩
    have := (((hn.carry g c b).integrable (bare I) a a q).re)
    refine this.congr (Filter.Eventually.of_forall fun r => ?_)
    change (∫ y, ((‖f y‖ : ℝ) : ℂ) ∂trace g c b r).re = ∫ y, ‖f y‖ ∂trace g c b r
    rw [integral_complex_ofReal, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
