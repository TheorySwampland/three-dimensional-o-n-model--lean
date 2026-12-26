module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Definition
import Mathlib.Tactic

/-! The enlarged reference space carries the original marginal on its
first coordinate. Integrating an arbitrary nonnegative reading first
draws a label and then the independent replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem Plan.le_one (hp : Plan C π) (x : World N V E m) (I : Finset E) : π x I ≤ 1 :=
  (single_le_sum (f := π x) (fun j _ => hp.nonneg x j) (mem_univ I)).trans_eq (hp.total x)

theorem measurable_out (G : Graph N V E) (m : ℕ) : Measurable (out (m := m) G) := by
  have hm : Measurable fun p : (World N V E m × World N V E m) × Finset E =>
      Fill.replaceWorld G p.2 p.1.1 p.1.2 :=
    measurable_from_prod_countable_left fun I => by
      have h := Fill.measurable_replaceWorld G m I
      unfold Function.uncurry at h
      exact h
  have hg : Measurable fun p : Sample N V E m => ((p.1,p.2.2),p.2.1) :=
    (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have h := hm.comp hg
  simp only [Function.comp_def] at h
  exact h

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem measurable_count : Measurable (count (N := N) (V := V) (E := E) (m := m)) :=
  (measurable_of_countable (fun I : Finset E => (I.card : ℝ))).comp measurable_snd.fst

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_base (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) {F : Sample N V E m → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂base G m Δ C R π) = ∑ I, ∫⁻ x, ENNReal.ofReal (π x I) *
      (∫⁻ y, F (x,I,y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ := by
  rw [base, lintegral_sum_measure, tsum_fintype]
  refine sum_congr rfl fun I _ => ?_
  have := Fill.refill_probability G (zero_lt_one.trans_le hC)
    (lt_of_lt_of_le (by norm_num) hκ) I
  have hm : Measurable fun p : World N V E m × World N V E m => (p.1,I,p.2) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hw : Measurable fun p : World N V E m × World N V E m => ENNReal.ofReal (π p.1 I) :=
    ((hp.measurable I).comp measurable_fst).ennreal_ofReal
  have hg : Measurable fun p : World N V E m × World N V E m => F (p.1,I,p.2) := hf.comp hm
  rw [lintegral_map hf hm, part, lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_prod _ (hw.mul hg).aemeasurable]
  simp only [Pi.mul_apply, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_first (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) {F : World N V E m → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z.1 ∂base G m Δ C R π) = ∫⁻ x, F x ∂G.law m Δ := by
  have h (I : Finset E) (x : World N V E m) :
      (∫⁻ _y, F x ∂Fill.refill G m Δ C R I) = F x := by
    have := Fill.refill_probability G (zero_lt_one.trans_le hC)
      (lt_of_lt_of_le (by norm_num) hκ) I
    rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_base G hC hκ hp (F := fun z => F z.1) (hf.comp measurable_fst)]
  simp only [h]
  rw [← lintegral_finsetSum _ (f := fun I x => ENNReal.ofReal (π x I) * F x)
    (fun I _ => (hp.measurable I).ennreal_ofReal.mul hf)]
  refine lintegral_congr fun x => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun I _ => hp.nonneg x I),
    hp.total, ENNReal.ofReal_one, one_mul]

omit [DecidableEq V] [DecidableEq E] in
theorem first_preserving (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) : MeasurePreserving Prod.fst (base G m Δ C R π) (G.law m Δ) := by
  refine ⟨measurable_fst, Measure.ext fun S hS => ?_⟩
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map (measurable_one.indicator hS) measurable_fst]
  exact lintegral_first G hC hκ hp (measurable_one.indicator hS)

omit [DecidableEq V] [DecidableEq E] in
theorem base_probability (G : Graph N V E) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) : IsProbabilityMeasure (base G m Δ C R π) := by
  have h := first_preserving G hC hκ hp
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mp (by rw [h.map_eq]; infer_instance)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
