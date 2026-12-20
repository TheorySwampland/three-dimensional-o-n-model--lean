module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.RegularSpectrum

/-! The frequency measure arguments of Critical.TorusDensity, Slice,
FrequencyRatio and RegularSpectrum with only their measure hypotheses.
They apply to a normalized scalar observable independently of its spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter Set Critical

variable {ρ : ProbabilityMeasure FrequencyTorus}

private theorem ac_of_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (e : X ≃ᵐ Y) (h : μ.map e ≪ ν.map e) : μ ≪ ν := by
  have he := h.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id,Measure.map_id] at he

/-- Project first onto the last coordinate and then onto the last two.
No assumption of absolute continuity of the transverse marginal is needed. -/
theorem absolutelyContinuous_of_axis
    (ha : ∀ i : Fin 3, ρ.toMeasure.map (fun p => (p i,removeAxis i p)) ≪
      phaseHaar.prod (ρ.toMeasure.map (removeAxis i))) : ρ.toMeasure ≪ frequencyHaar := by
  have h2 : ρ.toMeasure.map (fun p => p 2) ≪ phaseHaar := by
    have h := (ha 2).map measurable_fst
    rw [Measure.map_map measurable_fst ((measurable_pi_apply _).prodMk (measurable_removeAxis _)),
      Measure.map_fst_prod] at h
    exact h.trans ((Measure.AbsolutelyContinuous.refl _).smul_left _)
  have h12 : ρ.toMeasure.map (removeAxis 0) ≪ torusHaar (Fin 2) := by
    let e := MeasurableEquiv.piFinTwo (fun _ => UnitAddCircle)
    apply ac_of_equiv e
    rw [Measure.map_map e.measurable (measurable_removeAxis _),
      (measurePreserving_piFinTwo (fun _ => phaseHaar)).map_eq]
    let f : TransverseTorus → UnitAddCircle := fun q => q 1
    have hf : Measurable f := measurable_pi_apply 1
    have h := (ha 1).map (measurable_id.prodMap hf)
    rw [Measure.map_map (measurable_id.prodMap hf)
      ((measurable_pi_apply _).prodMk (measurable_removeAxis _)),
      ← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id,
      Measure.map_map hf (measurable_removeAxis _)] at h
    exact h.trans ((Measure.AbsolutelyContinuous.refl phaseHaar).prod h2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  apply ac_of_equiv e
  rw [(measurePreserving_piFinSuccAbove (fun _ => phaseHaar) 0).map_eq]
  exact (ha 0).trans ((Measure.AbsolutelyContinuous.refl phaseHaar).prod h12)

/-- A common transverse point and two independent angular coordinates. -/
theorem compare_axis_of_slices (i : Fin 3)
    (hs : ∀ᵐ q ∂torusHaar (Fin 2),
      HasAngularProfile (fun t => torusDensity ρ ((axisSplit i).symm (q,t)))) :
    ∀ᵐ z ∂frequencyHaar.prod phaseHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ (Function.update z.1 i z.2) * angleRatio (z.1 i) z.2 := by
  let D (q : TransverseTorus) (x : UnitAddCircle) := torusDensity ρ ((axisSplit i).symm (q,x))
  have hd : Measurable (Function.uncurry D) :=
    (measurable_torusDensity ρ).comp (axisSplit i).symm.measurable
  have hm : Measurable fun z : UnitAddCircle × UnitAddCircle => angleRatio z.1 z.2 := by
    unfold angleRatio
    have := continuous_angleNorm.measurable
    fun_prop
  have hp : ∀ᵐ z ∂(torusHaar (Fin 2)).prod (phaseHaar.prod phaseHaar),
      D z.1 z.2.1 ≤ D z.1 z.2.2 * angleRatio z.2.1 z.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact measurableSet_le (hd.comp (measurable_fst.prodMk measurable_snd.fst))
        ((hd.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hm.comp measurable_snd))
    filter_upwards [hs] with q hq
    have hc : Measurable (D q) := hd.comp (measurable_const.prodMk measurable_id)
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le (hc.comp measurable_fst)
      ((hc.comp measurable_snd).mul hm))).mpr hq.compare
  have h := (measurePreserving_prodAssoc (torusHaar (Fin 2)) phaseHaar phaseHaar).comp
    ((axisSplit_preserving i).prod (MeasurePreserving.id phaseHaar))
  filter_upwards [h.quasiMeasurePreserving.tendsto_ae.eventually hp] with z hz
  change torusDensity ρ ((axisSplit i).symm (axisSplit i z.1)) ≤
    torusDensity ρ ((axisSplit i).symm (removeAxis i z.1,z.2)) * angleRatio (z.1 i) z.2 at hz
  rwa [MeasurableEquiv.symm_apply_apply,axisSplit_replace] at hz

private def splice (S : Finset (Fin 3)) (p q : FrequencyTorus) : FrequencyTorus :=
  fun i => if i ∈ S then q i else p i

private theorem exchange_preserving (S : Finset (Fin 3)) :
    MeasurePreserving (fun z : FrequencyTorus × FrequencyTorus =>
      (splice S z.1 z.2,splice S z.2 z.1))
      (frequencyHaar.prod frequencyHaar) (frequencyHaar.prod frequencyHaar) := by
  let U (i : Fin 3) (z : UnitAddCircle × UnitAddCircle) := if i ∈ S then z.swap else z
  have he := measurePreserving_arrowProdEquivProdArrow UnitAddCircle UnitAddCircle (Fin 3)
    (fun _ => phaseHaar) (fun _ => phaseHaar)
  have hu (i) : MeasurePreserving (U i) (phaseHaar.prod phaseHaar)
      (phaseHaar.prod phaseHaar) := by
    by_cases h : i ∈ S
    · simpa only [U,ite_eq_left h] using Measure.measurePreserving_swap
        (μ := phaseHaar) (ν := phaseHaar)
    · rw [show U i = id from funext fun z => ite_eq_right h]
      exact MeasurePreserving.id _
  let e := MeasurableEquiv.arrowProdEquivProdArrow UnitAddCircle UnitAddCircle (Fin 3)
  have heq (z : FrequencyTorus × FrequencyTorus) :
      (splice S z.1 z.2,splice S z.2 z.1) = e (fun i => U i (e.symm z i)) := by
    change _ = ((fun i => (U i (z.1 i,z.2 i)).1),(fun i => (U i (z.1 i,z.2 i)).2))
    ext i <;> by_cases hi : i ∈ S <;> simp [U,splice,hi]
  rw [funext heq]
  exact he.comp ((measurePreserving_pi _ _ hu).comp he.symm)

/-- Swapping coordinates preserves joint Haar measure, so the three
one-coordinate estimates can be combined outside a single null set. -/
theorem compare_ae_of_axis {D : FrequencyTorus → ℝ}
    (ha : ∀ i : Fin 3, ∀ᵐ z ∂frequencyHaar.prod phaseHaar,
      D z.1 ≤ D (Function.update z.1 i z.2) * angleRatio (z.1 i) z.2) :
    ∀ᵐ z ∂frequencyHaar.prod frequencyHaar, D z.1 ≤ D z.2 * frequencyRatio z.1 z.2 := by
  have h (S : Finset (Fin 3)) : ∀ᵐ z ∂frequencyHaar.prod frequencyHaar,
      D z.1 ≤ D (splice S z.1 z.2) * ∏ i ∈ S, angleRatio (z.1 i) (z.2 i) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (p q) : splice ∅ p q = p := by ext; simp [splice]
      simp [he]
    | @insert i s hi ih =>
      have hev : MeasurePreserving (fun p : FrequencyTorus => p i) frequencyHaar phaseHaar :=
        measurePreserving_eval (fun _ => phaseHaar) i
      have hm := ((MeasurePreserving.id frequencyHaar).prod hev).comp (exchange_preserving s)
      filter_upwards [ih,hm.quasiMeasurePreserving.tendsto_ae.eventually (ha i)] with z hz hx
      change D (splice s z.1 z.2) ≤
        D (Function.update (splice s z.1 z.2) i (splice s z.2 z.1 i)) *
          angleRatio (splice s z.1 z.2 i) (splice s z.2 z.1 i) at hx
      have hu : Function.update (splice s z.1 z.2) i (z.2 i) = splice (insert i s) z.1 z.2 := by
        funext j
        by_cases hj : j = i <;> simp [splice,hj]
      rw [show splice s z.2 z.1 i = z.2 i by simp [splice,hi],
        show splice s z.1 z.2 i = z.1 i by simp [splice,hi],hu] at hx
      rw [Finset.prod_insert hi,← mul_assoc]
      exact hz.trans (mul_le_mul_of_nonneg_right hx (Finset.prod_nonneg
        fun _ _ => angleRatio_nonneg _ _))
  have he (p q) : splice Finset.univ p q = q := by ext; simp [splice]
  simpa only [he,frequencyRatio] using h Finset.univ

private theorem exists_comparison_set (D : FrequencyTorus → ℝ)
    (he : ∀ᵐ z ∂frequencyHaar.prod frequencyHaar, D z.1 ≤ D z.2 * frequencyRatio z.1 z.2) :
    ∃ U : Set FrequencyTorus, (∀ᵐ p ∂frequencyHaar, p ∈ U) ∧
      ∀ p ∈ U, ∀ q ∈ U, D p ≤ D q * frequencyRatio p q := by
  let U := {p | p ∈ offAxes ∧
    (∀ᵐ z ∂frequencyHaar, D p ≤ D z * frequencyRatio p z) ∧
    (∀ᵐ z ∂frequencyHaar, D z ≤ D p * frequencyRatio z p)}
  have hs := (Measure.measurePreserving_swap (μ := frequencyHaar)
    (ν := frequencyHaar)).quasiMeasurePreserving.tendsto_ae.eventually he
  refine ⟨U,ae_offAxes.and ((Measure.ae_ae_of_ae_prod he).and (Measure.ae_ae_of_ae_prod hs)),?_⟩
  intro p hp q hq
  have hc : ContinuousAt (fun z => D q * frequencyRatio z q * frequencyRatio p z) q :=
    (continuousAt_const.mul (continuousAt_frequencyRatio continuousAt_id continuousAt_const
      hq.1)).mul (continuousAt_frequencyRatio continuousAt_const continuousAt_id hp.1)
  have hi : D p ≤ D q * frequencyRatio q q * frequencyRatio p q := by
    refine le_of_ae_at (μ := frequencyHaar) (f := fun _ => D p) continuousAt_const hc
      (Eventually.of_forall fun _ => trivial) ?_
    filter_upwards [hp.2.1,hq.2.2] with z h1 h2 _
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (frequencyRatio_nonneg _ _))
  simpa only [frequencyRatio_self,mul_one] using hi

/-- The infimum of the multiplicative upper bounds on a conull comparison
set gives a representative continuous off the coordinate planes. -/
theorem regularSpectrum_of_compare_ae
    (he : ∀ᵐ z ∂frequencyHaar.prod frequencyHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ z.2 * frequencyRatio z.1 z.2) :
    ∃ F, RegularSpectrum ρ F := by
  obtain ⟨U,hU,hcomp⟩ := exists_comparison_set (torusDensity ρ) he
  let s (p : FrequencyTorus) := (fun q => torusDensity ρ q * frequencyRatio p q) '' U
  have hne (p) : (s p).Nonempty := Set.Nonempty.image _ hU.exists
  have hl (p) : 0 ∈ lowerBounds (s p) := by
    rintro _ ⟨q,_,rfl⟩
    exact mul_nonneg ENNReal.toReal_nonneg (frequencyRatio_nonneg p q)
  have hu (p q) (hq : q ∈ U) : sInf (s p) ≤ torusDensity ρ q * frequencyRatio p q :=
    csInf_le ⟨0,hl p⟩ (mem_image_of_mem _ hq)
  refine ⟨fun p => sInf (s p),fun p => le_csInf (hne p) (hl p),?_,?_⟩
  · filter_upwards [hU] with p hp
    apply le_antisymm
    · simpa only [frequencyRatio_self,mul_one] using hu p p hp
    · refine le_csInf (hne p) ?_
      rintro _ ⟨q,hq,rfl⟩
      exact hcomp p hp q hq
  intro p r _ hr
  refine (div_le_iff₀ (frequencyRatio_pos p r)).mp (le_csInf (hne r) ?_)
  rintro _ ⟨q,hq,rfl⟩
  rw [div_le_iff₀ (frequencyRatio_pos p r),mul_assoc,mul_comm (frequencyRatio r q)]
  exact (hu p q hq).trans (mul_le_mul_of_nonneg_left (frequencyRatio_triangle p r q hr)
    ENNReal.toReal_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
