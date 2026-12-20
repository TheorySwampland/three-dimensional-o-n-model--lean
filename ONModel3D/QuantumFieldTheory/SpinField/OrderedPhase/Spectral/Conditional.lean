module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ConditionalDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AngularShift

/-! The conditional phase density gives an angular profile of the joint
Radon–Nikodym derivative. Its comparison under a doubled independent
phase applies equally to coordinate and face-diagonal frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter MeasureTheory UnitAddTorus Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology ComplexConjugate

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}
  {u : Fin 2 → Site} {v : Site}

open Real

theorem Frame.angular_profile (h : Frame G u v) (hρ : RegularInput G ρ) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂torusHaar (Fin 2), HasAngularProfile (fun t => frameDensity μ (q,t)) := by
  let μ := (frameLaw ρ u v).toMeasure
  have he := Measure.ae_rnDeriv_ne_zero_imp_of_ae (torusHaar (Fin 2))
    (h.conditional_phaseLaw hρ)
  filter_upwards [he,frameDensity_decompose μ] with q hq hd
  by_cases hz : μ.fst.rnDeriv (torusHaar (Fin 2)) q = 0
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun _ _ _ _ _ => le_rfl,?_,?_⟩
    · intro x _ y _ _
      simp
    · filter_upwards [hd] with t ht
      rw [ht,hz,ENNReal.toReal_zero,zero_mul]
  obtain ⟨g,hg,hcond⟩ := hq hz
  let c := (μ.fst.rnDeriv (torusHaar (Fin 2)) q).toReal * (2 * π)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun x => c * g x,fun x => mul_nonneg hc (hg.nonneg x),
    fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hg.decreasing hx hy hxy) hc,?_,?_⟩
  · intro x hx y hy hxy
    simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left (hg.weighted hx hy hxy) hc
  · filter_upwards [hd,hg.derivative] with t ht ht'
    rw [ht,hcond,ht',← mul_assoc]

theorem Frame.normal_shift (h : Frame G u v) (hρ : RegularInput G ρ) :
    ∀ᵐ z ∂frameHaar.prod phaseHaar,
      angleNorm z.1.2 < angleNorm (z.1.2 + (z.2 + z.2)) →
      frameDensity (frameLaw ρ u v).toMeasure (z.1.1,z.1.2 + (z.2 + z.2)) ≤
        frameDensity (frameLaw ρ u v).toMeasure z.1 := by
  let f := frameDensity (frameLaw ρ u v).toMeasure
  let t (w : UnitAddCircle × UnitAddCircle) := w.1 + (w.2 + w.2)
  let P (z : TransverseTorus × UnitAddCircle × UnitAddCircle) :=
    angleNorm z.2.1 < angleNorm (t z.2) → f (z.1,t z.2) ≤ f (z.1,z.2.1)
  have hm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have ht : Measurable t := measurable_fst.add (measurable_snd.add measurable_snd)
  have ha := continuous_angleNorm.measurable
  have hP : MeasurableSet {z | P z} :=
    (measurableSet_lt (ha.comp measurable_snd.fst) (ha.comp (ht.comp measurable_snd))).imp
      (measurableSet_le (hm.comp (measurable_fst.prodMk (ht.comp measurable_snd)))
        (hm.comp (measurable_fst.prodMk measurable_snd.fst)))
  have he : ∀ᵐ z ∂(torusHaar (Fin 2)).prod (phaseHaar.prod phaseHaar), P z := by
    refine (Measure.ae_prod_iff_ae_ae hP).mpr ?_
    filter_upwards [h.angular_profile hρ] with q hq
    have hs : MeasurableSet {w | P (q,w)} := measurable_prodMk_left hP
    exact (Measure.ae_prod_iff_ae_ae hs).mpr hq.shift
  exact (measurePreserving_prodAssoc (torusHaar (Fin 2)) phaseHaar phaseHaar
    ).quasiMeasurePreserving.tendsto_ae.eventually he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
