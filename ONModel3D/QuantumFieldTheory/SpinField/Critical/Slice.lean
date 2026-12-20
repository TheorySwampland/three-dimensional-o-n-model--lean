module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FrameDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellSpectrum

/-! Compare the common three-dimensional density at two angles on a
coordinate line. The two angles are integrated independently while
the transverse point is shared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Real Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

def angleRatio (x y : UnitAddCircle) : ℝ := (max 1 (angleNorm y / angleNorm x))^2

theorem angleRatio_nonneg (x y : UnitAddCircle) : 0 ≤ angleRatio x y := sq_nonneg _

def axisSplit (i : Fin 3) : FrequencyTorus ≃ᵐ TransverseTorus × UnitAddCircle :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).trans
    MeasurableEquiv.prodComm

theorem axisSplit_apply (i : Fin 3) (p : FrequencyTorus) :
    axisSplit i p = (removeAxis i p,p i) := rfl

theorem axisSplit_replace (i : Fin 3) (p : FrequencyTorus) (y : UnitAddCircle) :
    (axisSplit i).symm (removeAxis i p,y) = Function.update p i y := by
  apply (axisSplit i).injective
  rw [MeasurableEquiv.apply_symm_apply,axisSplit_apply,Function.update_self]
  refine Prod.ext (funext fun j => ?_) rfl
  exact (Function.update_of_ne (Fin.succAbove_ne i j) _ _).symm

theorem axisSplit_preserving (i : Fin 3) :
    MeasurePreserving (axisSplit i) (torusHaar (Fin 3)) frameHaar :=
  Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ => phaseHaar) i)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus}

theorem axis_density_ae (ρ : ProbabilityMeasure FrequencyTorus) (i : Fin 3) :
    ∀ᵐ z ∂frameHaar, torusDensity ρ ((axisSplit i).symm z) =
      frameDensity (frameLaw ρ (axisTransverse i) (Pi.single i 1)).toMeasure z := by
  have h := (axisSplit i).measurableEmbedding.rnDeriv_map ρ.toMeasure (torusHaar (Fin 3))
  rw [(axisSplit_preserving i).map_eq] at h
  have he : (frameLaw ρ (axisTransverse i) (Pi.single i 1)).toMeasure =
      ρ.toMeasure.map (axisSplit i) := by
    rw [frameLaw,ProbabilityMeasure.toMeasure_map,frequencyFrame_axis]
    rfl
  rw [he]
  have hm := (axisSplit_preserving i).symm
  filter_upwards [hm.quasiMeasurePreserving.tendsto_ae.eventually h] with z hz
  simp only [MeasurableEquiv.apply_symm_apply] at hz
  exact congrArg ENNReal.toReal hz.symm

theorem RepresentsSpinCorrelation.angular_slices (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) (i : Fin 3) :
    ∀ᵐ q ∂torusHaar (Fin 2), HasAngularProfile (fun t => torusDensity ρ ((axisSplit i).symm (q,t))) := by
  filter_upwards [(frameReflection_axis hr hs i).angular_profile hρ hr hs,
    Measure.ae_ae_of_ae_prod (axis_density_ae ρ i)] with q hq he
  obtain ⟨g,hg,hdec,hinc,hg'⟩ := hq
  refine ⟨g,hg,hdec,hinc,?_⟩
  filter_upwards [he,hg'] with t h1 h2
  exact h1.trans h2

theorem RepresentsSpinCorrelation.compare_axis (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) (i : Fin 3) :
    ∀ᵐ z ∂(torusHaar (Fin 3)).prod phaseHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ (Function.update z.1 i z.2) * angleRatio (z.1 i) z.2 := by
  let D (q : TransverseTorus) (x : UnitAddCircle) := torusDensity ρ ((axisSplit i).symm (q,x))
  have hd : Measurable (Function.uncurry D) :=
    (measurable_torusDensity ρ).comp (axisSplit i).symm.measurable
  have hmeas : Measurable (fun z : UnitAddCircle × UnitAddCircle => angleRatio z.1 z.2) := by
    unfold angleRatio
    have := continuous_angleNorm.measurable
    fun_prop
  have hpair : ∀ᵐ z ∂(torusHaar (Fin 2)).prod (phaseHaar.prod phaseHaar),
      D z.1 z.2.1 ≤ D z.1 z.2.2 * angleRatio z.2.1 z.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact measurableSet_le (hd.comp (measurable_fst.prodMk measurable_snd.fst))
        ((hd.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hmeas.comp measurable_snd))
    filter_upwards [hρ.angular_slices hr hs i] with q hq
    have hc : Measurable (D q) := hd.comp (measurable_const.prodMk measurable_id)
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le (hc.comp measurable_fst)
      ((hc.comp measurable_snd).mul hmeas))).mpr hq.compare
  have hm := (measurePreserving_prodAssoc (torusHaar (Fin 2)) phaseHaar phaseHaar).comp
    ((axisSplit_preserving i).prod (MeasurePreserving.id phaseHaar))
  filter_upwards [hm.quasiMeasurePreserving.tendsto_ae.eventually hpair] with z hz
  change torusDensity ρ ((axisSplit i).symm (axisSplit i z.1)) ≤
    torusDensity ρ ((axisSplit i).symm (removeAxis i z.1,z.2)) * angleRatio (z.1 i) z.2 at hz
  rwa [MeasurableEquiv.symm_apply_apply,axisSplit_replace] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
