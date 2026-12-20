module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DiagonalDensity

/-! Vary the normal angle by twice an independent phase. The two
transverse modes then coincide while each marginal remains Haar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

theorem phaseDouble_preserving :
    MeasurePreserving (fun t : UnitAddCircle => t + t) phaseHaar phaseHaar := by
  let d : UnitAddCircle →+ UnitAddCircle :=
    ⟨⟨fun t => t+t,zero_add _⟩,fun _ _ => add_add_add_comm _ _ _ _⟩
  exact AddMonoidHom.measurePreserving (f := d) (continuous_id.add continuous_id)
    (fun t => ⟨halfPhase t,halfPhase_add t⟩) rfl

theorem HasAngularProfile.shift {W : UnitAddCircle → ℝ} (h : HasAngularProfile W) :
    ∀ᵐ x ∂phaseHaar, ∀ᵐ s ∂phaseHaar,
      angleNorm x < angleNorm (x + (s+s)) → W (x + (s+s)) ≤ W x := by
  obtain ⟨g,_,hd,_,he⟩ := h
  have h0 : ∀ᵐ t ∂phaseHaar, t ≠ 0 := by simp [ae_iff]
  filter_upwards [he,h0] with x hx hx'
  have hm := (measurePreserving_add_left phaseHaar x).comp phaseDouble_preserving
  filter_upwards [hm.quasiMeasurePreserving.tendsto_ae.eventually he] with s hs hlt
  change W (x + (s+s)) = _ at hs
  rw [hs,hx]
  have hp := angleNorm_pos hx'
  exact hd ⟨hp,angleNorm_le x⟩ ⟨hp.trans hlt,angleNorm_le _⟩ hlt.le

theorem FrameReflection.normal_shift {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}
    (h : FrameReflection ν u v) (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ∀ᵐ z ∂frameHaar.prod phaseHaar,
      angleNorm z.1.2 < angleNorm (z.1.2 + (z.2 + z.2)) →
      frameDensity (frameLaw ρ u v).toMeasure (z.1.1,z.1.2 + (z.2 + z.2)) ≤
        frameDensity (frameLaw ρ u v).toMeasure z.1 := by
  let f := frameDensity (frameLaw ρ u v).toMeasure
  let t (w : UnitAddCircle × UnitAddCircle) := w.1 + (w.2 + w.2)
  have hm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have ht : Measurable t := measurable_fst.add (measurable_snd.add measurable_snd)
  have ha := continuous_angleNorm.measurable
  have he : ∀ᵐ z ∂(torusHaar (Fin 2)).prod (phaseHaar.prod phaseHaar),
      angleNorm z.2.1 < angleNorm (t z.2) → f (z.1,t z.2) ≤ f (z.1,z.2.1) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurableSet_lt (ha.comp measurable_snd.fst)
        (ha.comp (ht.comp measurable_snd))).imp (measurableSet_le
          (hm.comp (measurable_fst.prodMk (ht.comp measurable_snd)))
          (hm.comp (measurable_fst.prodMk measurable_snd.fst)))
    filter_upwards [h.angular_profile hρ hr hs] with q hq
    exact (Measure.ae_prod_iff_ae_ae
      ((measurableSet_lt (ha.comp measurable_fst) (ha.comp ht)).imp (measurableSet_le
        (hm.comp (measurable_const.prodMk ht))
        (hm.comp (measurable_const.prodMk measurable_fst))))).mpr hq.shift
  exact (measurePreserving_prodAssoc (torusHaar (Fin 2)) phaseHaar phaseHaar
    ).quasiMeasurePreserving.tendsto_ae.eventually he

variable (e : Equiv.Perm (Fin 3))

def diagonalSlide (z : FrequencyTorus × UnitAddCircle) : FrequencyTorus :=
  z.1 + frequencyTriple e z.2 (-z.2) 0

theorem continuous_diagonalSlide : Continuous (diagonalSlide e) := by
  apply continuous_fst.add
  refine continuous_pi fun i => ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i <;> simp <;> fun_prop

theorem diagonalSlide_preserving :
    MeasurePreserving (diagonalSlide e) (frequencyHaar.prod phaseHaar) frequencyHaar := by
  have hm := (continuous_diagonalSlide e).measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply_symm (hm hs)]
  have he (t : UnitAddCircle) :
      frequencyHaar ((fun p => (p,t)) ⁻¹' (diagonalSlide e ⁻¹' s)) = frequencyHaar s :=
    (measurePreserving_add_right frequencyHaar (frequencyTriple e t (-t) 0)).measure_preimage
      hs.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem diagonalFrequency_slide (z : FrequencyTorus × UnitAddCircle) :
    diagonalFrequency e (diagonalSlide e z) =
      ((diagonalFrequency e z.1).1, (diagonalFrequency e z.1).2 + (z.2 + z.2)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [diagonalFrequency_apply,diagonalSlide]
    abel
  · simp [diagonalFrequency_apply,diagonalSlide]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
