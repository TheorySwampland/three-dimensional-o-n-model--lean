module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Pair
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conditional law given the past. A likelihood which reads the past only does not
change it. See non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report ProbabilityTheory

variable {Ω : Type}

/-- A pointwise version of the conditional law given `p`. -/
structure Past (p : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (κ : Ω → Measure Ω) : Prop where
  le : p ≤ mΩ
  prob : ∀ ω, IsProbabilityMeasure (κ ω)
  measurable : ∀ H : Ω → ℝ, Tame H → Measurable[p] fun ω => ∫ ω', H ω' ∂κ ω
  pull : ∀ G H : Ω → ℝ, Measurable[p] G → Tame G → Tame H →
    ∫ ω, G ω * H ω ∂μ = ∫ ω, G ω * ∫ ω', H ω' ∂κ ω ∂μ

theorem exists_past {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hp : p ≤ mΩ) :
    Past p μ (condExpKernel μ p) where
  le := hp
  prob ω := by
    have : Nonempty Ω := ⟨ω⟩
    infer_instance
  measurable H hH := (hH.1.stronglyMeasurable.integral_condExpKernel (m := p) (μ := μ)).measurable
  pull G H hG hG' hH := by
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (g := H) hG.stronglyMeasurable
      (hG'.mul hH).integrable hH.integrable
    rw [← integral_condExp hp]
    refine integral_congr_ae ?_
    filter_upwards [h1, condExp_ae_eq_integral_condExpKernel hp hH.integrable] with ω h2 h3
    rw [show (fun ω => G ω * H ω) = G * H from rfl, h2, Pi.mul_apply, h3]

variable {V : Type} {p : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {K l b : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Ω → Measure Ω}
  {ξ : Record K}

omit [IsProbabilityMeasure μ] in
theorem Past.tame (hP : Past p μ κ) {H : Ω → ℝ} (hH : Tame H) :
    Tame fun ω => ∫ ω', H ω' ∂κ ω := by
  obtain ⟨B, hB⟩ := hH.2
  refine ⟨(hP.measurable H hH).mono hP.le le_rfl, B, fun ω => ?_⟩
  have := hP.prob ω
  have h := norm_integral_le_of_norm_le_const (μ := κ ω) (f := H) (ae_of_all _ hB)
  simpa using h

theorem tame_like (hq : Signal q) (k : ℕ) (ξ : Record K) : Tame (P.like q k ξ) := by
  unfold Protocol.like
  refine tame_prod _ fun i _ => ?_
  have h : Tame (q (P.site i)) := ⟨hq.measurable _, 1, hq.bounded _⟩
  exact tame_add (tame_const 1) ((tame_const _).mul h)

omit mΩ in
theorem like_past (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) (ξ : Record K) :
    Measurable[p] (P.like q b ξ) := by
  unfold Protocol.like
  refine @Finset.measurable_fun_prod _ _ _ _ _ _ p _ _ fun i hi => ?_
  exact ((h i (Finset.mem_filter.mp hi).2).const_mul _).const_add _

/-- Against a quantity of the past a reading may be replaced by its conditional mean. -/
theorem cond_past (hq : Signal q) (hP : Past p μ κ) (hlb : l ≤ b) (hb : b ≤ K)
    (h : ∀ i : Fin K, i.val < b → Measurable[p] (q (P.site i))) {G H : Record K → Ω → ℝ}
    (hG : ∀ ξ, Measurable[p] (G ξ)) (hG' : ∀ ξ, Tame (G ξ)) (hH : ∀ ξ, Tame (H ξ))
    (kG : ∀ ω, Known b fun ξ => G ξ ω) (kH : Known b H) :
    P.cond q μ l (fun ξ ω => G ξ ω * H ξ ω) ξ =
      P.cond q μ l (fun ξ ω => G ξ ω * ∫ ω', H ξ ω' ∂κ ω) ξ := by
  have hq' := hq.regular μ
  have hi (ξ : Record K) := ((hG' ξ).mul (hH ξ)).integrable (μ := μ)
  have hi' (ξ : Record K) := ((hG' ξ).mul (hP.tame (hH ξ))).integrable (μ := μ)
  rw [P.cond_eq, P.cond_eq,
    P.sum_integral hq' hlb hb (fun ω => (kG ω).comp₂ kH fun a f => a * f ω) hi,
    P.sum_integral hq' hlb hb (fun ω => (kG ω).comp₂ kH fun a f => a * ∫ ω', f ω' ∂κ ω) hi']
  refine congrArg (· / _) (Finset.sum_congr rfl fun ξ' _ => ?_)
  have h1 := hP.pull (fun ω => G ξ' ω * P.like q b ξ' ω) (H ξ') ((hG ξ').mul (like_past h ξ'))
    ((hG' ξ').mul (tame_like hq b ξ')) (hH ξ')
  simpa only [mul_right_comm] using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
