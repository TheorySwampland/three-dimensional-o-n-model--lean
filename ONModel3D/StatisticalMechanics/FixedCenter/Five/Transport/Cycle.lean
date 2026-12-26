module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan

/-! Cyclic monotonicity of optimal plans. On finitely many independent copies, permute
one marginal whenever the permutation strictly improves the total cost on a small ball.
Averaging the copies gives a competitor for the original problem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Metric
open scoped ENNReal Topology

section Exchange

variable {n : ℕ} {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {P : Measure Ω} {s : Set Ω} {f g : Fin n → Ω → A}

/-- Replace each copy by its modified version on the same event and average the new laws. -/
private def exchange (P : Measure Ω) (s : Set Ω) (f g : Fin n → Ω → A) : Measure A :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, ((P.restrict s).map (g i) + (P.restrict sᶜ).map (f i))

private theorem map_exchange {π : Measure A} (hn : n ≠ 0) (hs : MeasurableSet s)
    (hf : ∀ i, MeasurePreserving (f i) P π) (hg : ∀ i, Measurable (g i))
    {p : A → B} (hp : Measurable p) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, p ∘ g i = p ∘ f (σ i)) : (exchange P s f g).map p = π.map p := by
  rw [exchange, Measure.map_smul _ hp.aemeasurable, Measure.map_finset_sum hp.aemeasurable]
  have e (i : Fin n) : ((P.restrict s).map (g i) + (P.restrict sᶜ).map (f i)).map p =
      (P.restrict s).map (p ∘ f (σ i)) + (P.restrict sᶜ).map (p ∘ f i) := by
    rw [Measure.map_add _ _ hp, Measure.map_map hp (hg i), Measure.map_map hp (hf i).measurable,
      hσ i]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => (P.restrict s).map (p ∘ f i)),
    ← Finset.sum_add_distrib]
  have e' (i : Fin n) : (P.restrict s).map (p ∘ f i) + (P.restrict sᶜ).map (p ∘ f i) =
      π.map p := by
    rw [← Measure.map_add _ _ (hp.comp (hf i).measurable), Measure.restrict_add_restrict_compl hs,
      ← Measure.map_map hp (hf i).measurable, (hf i).map_eq]
  simp_rw [e']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), one_smul]

private theorem integral_exchange {C : A → ℝ} (hC : Measurable C)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf' : ∀ i, IntegrableOn (C ∘ f i) sᶜ P) (hg' : ∀ i, IntegrableOn (C ∘ g i) s P) :
    (∫ z, C z ∂exchange P s f g) =
      (n : ℝ)⁻¹ * ((∫ x in s, ∑ i, C (g i x) ∂P) + ∫ x in sᶜ, ∑ i, C (f i x) ∂P) := by
  have hfm (i : Fin n) : Integrable C ((P.restrict sᶜ).map (f i)) :=
    (integrable_map_measure hC.aestronglyMeasurable (hf i).aemeasurable).mpr (hf' i)
  have hgm (i : Fin n) : Integrable C ((P.restrict s).map (g i)) :=
    (integrable_map_measure hC.aestronglyMeasurable (hg i).aemeasurable).mpr (hg' i)
  rw [exchange, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun i _ => (hgm i).add_measure (hfm i)),
    integral_finsetSum (f := fun i x => C (g i x)) _ (fun i _ => hg' i), integral_finsetSum (f := fun i x => C (f i x)) _ (fun i _ => hf' i),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hgm i) (hfm i), integral_map (hg i).aemeasurable hC.aestronglyMeasurable,
    integral_map (hf i).aemeasurable hC.aestronglyMeasurable]

private theorem integral_exchange_lt {π : Measure A} {C : A → ℝ}
    (hn : n ≠ 0) (hs : MeasurableSet s) (hpos : 0 < P s)
    (hf : ∀ i, MeasurePreserving (f i) P π) (hg : ∀ i, Measurable (g i))
    (hC : Measurable C) (hint : Integrable C π) (hg' : ∀ i, IntegrableOn (C ∘ g i) s P)
    (hbetter : ∀ x ∈ s, (∑ i, C (g i x)) < ∑ i, C (f i x)) :
    (∫ z, C z ∂exchange P s f g) < ∫ z, C z ∂π := by
  have hf' (i : Fin n) : Integrable (C ∘ f i) P :=
    (hf i).integrable_comp hint.aestronglyMeasurable |>.mpr hint
  have F : Integrable (fun x => ∑ i, C (f i x)) P := integrable_finsetSum _ (fun i _ => hf' i)
  have G : IntegrableOn (fun x => ∑ i, C (g i x)) s P :=
    integrable_finsetSum _ (fun i _ => hg' i)
  have improve : (∫ x in s, ∑ i, C (g i x) ∂P) < ∫ x in s, ∑ i, C (f i x) ∂P := by
    rw [← sub_pos, ← integral_sub F.integrableOn G]
    have hnonneg : 0 ≤ᵐ[P.restrict s] fun x => (∑ i, C (f i x)) - ∑ i, C (g i x) := by
      filter_upwards [ae_restrict_mem hs] with x hx
      exact sub_nonneg.mpr (hbetter x hx).le
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg (F.integrableOn.sub G)).mpr
    refine lt_of_lt_of_le ?_ (measure_mono (s := s) fun x hx => (sub_pos.mpr (hbetter x hx)).ne')
    rwa [Measure.restrict_apply_self]
  have e : (∫ x, ∑ i, C (f i x) ∂P) = (n : ℝ) * ∫ z, C z ∂π := by
    rw [integral_finsetSum (f := fun i x => C (f i x)) _ (fun i _ => hf' i)]
    have eq (i : Fin n) : (∫ x, C (f i x) ∂P) = ∫ z, C z ∂π := by
      rw [← (hf i).map_eq, integral_map (hf i).measurable.aemeasurable hC.aestronglyMeasurable]
    simp [eq]
  rw [integral_exchange hC (fun i => (hf i).measurable) hg
    (fun i => (hf' i).integrableOn) hg']
  apply (inv_mul_lt_iff₀ (show 0 < (n : ℝ) by positivity)).mpr
  rw [← e, ← integral_add_compl hs F]
  exact add_lt_add_left improve _

end Exchange

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsProbabilityMeasure μ] {π : Measure (E × E)} {C : E × E → ℝ}

/-- The support of an optimal plan is cyclically monotone. -/
theorem IsOptimal.cyclic (hπ : IsOptimal μ ν C π) (hC : Continuous C) (hint : Integrable C π) :
    Cyclic C π.support := by
  intro n z hz σ
  by_cases hn : n = 0
  · subst n
    simp
  by_contra! h
  have := hπ.toIsPlan.probability
  let P := Measure.pi (fun _ : Fin n => π)
  let f : Fin n → (Fin n → E × E) → E × E := fun i x => x i
  let g : Fin n → (Fin n → E × E) → E × E := fun i x => ((x (σ i)).1, (x i).2)
  have hf (i : Fin n) : MeasurePreserving (f i) P π := measurePreserving_eval (fun _ => π) i
  have hg (i : Fin n) : Continuous (g i) :=
    (continuous_apply (σ i)).fst.prodMk (continuous_apply i).snd
  have hop : IsOpen {x | (∑ i, C (g i x)) < ∑ i, C (f i x)} :=
    isOpen_lt (continuous_finsetSum _ (fun i _ => hC.comp (hg i)))
      (continuous_finsetSum _ (fun i _ => hC.comp (continuous_apply i)))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds (show z ∈ _ from h))
  have hpos : 0 < P (ball z r) := by
    unfold P
    rw [Measure.pi_ball _ _ hr]
    exact pos_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ =>
      ((Measure.mem_support_iff_forall _).mp (hz i) _ (ball_mem_nhds _ hr)).ne'
  have hi (i : Fin n) : IntegrableOn (C ∘ g i) (ball z r) P :=
    ((hC.comp (hg i)).continuousOn.integrableOn_compact
        (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  have hplan : IsPlan μ ν (exchange P (ball z r) f g) := by
    constructor
    · exact (map_exchange hn measurableSet_ball hf (fun i => (hg i).measurable)
        measurable_fst σ (fun i => rfl)).trans hπ.fst
    · exact (map_exchange hn measurableSet_ball hf (fun i => (hg i).measurable)
        measurable_snd (Equiv.refl _) (fun i => rfl)).trans hπ.snd
  exact (hπ.minimal _ hplan).not_gt (integral_exchange_lt hn measurableSet_ball hpos hf
    (fun i => (hg i).measurable) hC.measurable hint hi (fun _ hx => hr' hx))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
