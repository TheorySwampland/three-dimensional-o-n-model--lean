module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellSpectrum

/-! An integrable function on the period cube whose lattice Fourier
coefficients all vanish is zero almost everywhere. The positive and negative
parts have the same image on the dual torus, and the cube is recovered from
the torus up to a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open MeasureTheory Set Real UnitAddTorus
open scoped ENNReal
open QuantumFieldTheory.SpinField.Critical

theorem zone_eq : zone = frequencyCell := (pi_univ_Icc _ _).symm

theorem wave_eq (k : Momentum) (x : Site) :
    Complex.exp (Complex.I * (∑ i, k i * (x i : ℝ) : ℝ)) = mFourier x (toFrequency k) := by
  rw [mFourier_toFrequency,planeWave,mul_comm]
  simp only [ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint,one_mul]

private def recover (p : FrequencyTorus) : Momentum :=
  fun i => 2 * π * (AddCircle.measurableEquivIoc 1 (-(1/2)) (p i)).val

private theorem measurable_recover : Measurable recover :=
  Measurable.of_eval fun i => measurable_const.mul (measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIoc 1 (-(1/2))).measurable.comp (measurable_pi_apply i)))

private theorem recover_toFrequency {k : Momentum} (hk : ∀ i, k i ∈ Ioc (-π) π) :
    recover (toFrequency k) = k := by
  funext i
  have hp : 0 < 2 * π := by positivity
  have hm : (2 * π)⁻¹ * k i ∈ Ioc (-(1/2) : ℝ) (-(1/2) + 1) := by
    rw [← div_eq_inv_mul]
    constructor
    · rw [lt_div_iff₀ hp]
      linarith [(hk i).1]
    · rw [div_le_iff₀ hp]
      linarith [(hk i).2]
  change 2 * π * (AddCircle.equivIoc 1 (-(1/2)) (toPhase (k i))).val = k i
  rw [toPhase,AddCircle.equivIoc_coe_of_mem hm,mul_inv_cancel_left₀ hp.ne']

private theorem recover_ae :
    ∀ᵐ k ∂(volume.restrict zone : Measure Momentum), recover (toFrequency k) = k := by
  have h : (univ.pi fun _ : Fin 3 => Ioc (-π) π) =ᵐ[volume] zone := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ => -π) (g := fun _ => π)
  rw [← Measure.restrict_congr_set h]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with k hk
  exact recover_toFrequency fun i => hk i (mem_univ i)

private theorem integral_part {u : Momentum → ℝ} (hu : IntegrableOn u zone) (x : Site) :
    (∫ p, mFourier x p ∂((volume.restrict zone).withDensity
      fun k => ENNReal.ofReal (u k)).map toFrequency) =
        ∫ k in zone, ((max (u k) 0 : ℝ) : ℂ) * mFourier x (toFrequency k) := by
  rw [integral_map continuous_toFrequency.aemeasurable
    (mFourier x).continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hu.1.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',Complex.real_smul]

private theorem integrable_mode {u : Momentum → ℝ} (hu : IntegrableOn u zone) (x : Site) :
    IntegrableOn (fun k => (u k : ℂ) * mFourier x (toFrequency k)) zone :=
  hu.ofReal.mul_bdd (c := 1)
    ((mFourier x).continuous.comp continuous_toFrequency).aestronglyMeasurable
    (.of_forall fun _ => (norm_mode x _).le)

private theorem ae_zero_real {u : Momentum → ℝ} (hu : IntegrableOn u zone)
    (h : ∀ x : Site, (∫ k in zone, (u k : ℂ) * mFourier x (toFrequency k)) = 0) :
    u =ᵐ[volume.restrict zone] 0 := by
  let m : Measure Momentum := volume.restrict zone
  let P := m.withDensity fun k => ENNReal.ofReal (u k)
  let Q := m.withDensity fun k => ENNReal.ofReal (-u k)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hu.2
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hu.neg.2
  have he : P.map toFrequency = Q.map toFrequency := by
    apply measure_eq_of_modes
    intro x
    refine (integral_part hu x).trans (Eq.trans ?_ (integral_part hu.neg x).symm)
    rw [← sub_eq_zero,
      ← integral_sub (integrable_mode hu.pos_part x) (integrable_mode hu.neg.pos_part x),← h x]
    congr 1 with k
    rw [← sub_mul,← Complex.ofReal_sub,Pi.neg_apply]
    congr 2
    rcases le_total 0 (u k) with hk | hk <;> simp [hk]
  have hr (M : Measure Momentum) (hM : M ≪ m) : (M.map toFrequency).map recover = M := by
    rw [Measure.map_map measurable_recover continuous_toFrequency.measurable]
    exact (Measure.map_congr (g := id) (hM.ae_le recover_ae)).trans Measure.map_id
  have heq : P = Q := by
    rw [← hr P (withDensity_absolutelyContinuous _ _),he,
      hr Q (withDensity_absolutelyContinuous _ _)]
  have hd := (withDensity_eq_iff_of_sigmaFinite hu.1.aemeasurable.ennreal_ofReal
    hu.neg.1.aemeasurable.ennreal_ofReal).mp heq
  filter_upwards [hd] with k hk
  rcases lt_trichotomy (u k) 0 with hl | hl | hl
  · simp [ENNReal.ofReal_of_nonpos hl.le,hl.not_ge] at hk
  · exact hl
  · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hl.le),hl.not_ge] at hk

/-- Vanishing Fourier coefficients on the period cube force the function to vanish. -/
theorem ae_zero_of_modes {g : Momentum → ℂ} (hg : IntegrableOn g zone)
    (h : ∀ x : Site, (∫ k in zone, g k * mFourier x (toFrequency k)) = 0) :
    g =ᵐ[volume.restrict zone] 0 := by
  have hi (x : Site) : IntegrableOn (fun k => g k * mFourier x (toFrequency k)) zone :=
    hg.mul_bdd (c := 1) ((mFourier x).continuous.comp continuous_toFrequency).aestronglyMeasurable
      (.of_forall fun _ => (norm_mode x _).le)
  have hc (x : Site) : (∫ k in zone, starRingEnd ℂ (g k) * mFourier x (toFrequency k)) = 0 := by
    have hx := congrArg (starRingEnd ℂ) (h (-x))
    rw [← integral_conj,map_zero] at hx
    simpa only [map_mul,mFourier_neg,Complex.conj_conj] using hx
  have hci (x : Site) :
      IntegrableOn (fun k => starRingEnd ℂ (g k) * mFourier x (toFrequency k)) zone :=
    (Complex.conjLIE.integrable_comp_iff.mpr hg).mul_bdd (c := 1)
      ((mFourier x).continuous.comp continuous_toFrequency).aestronglyMeasurable
      (.of_forall fun _ => (norm_mode x _).le)
  have h1 := ae_zero_real hg.re fun x => by
    have he (k : Momentum) : ((RCLike.re (g k) : ℝ) : ℂ) * mFourier x (toFrequency k) =
        2⁻¹ * (g k * mFourier x (toFrequency k) +
          starRingEnd ℂ (g k) * mFourier x (toFrequency k)) := by
      rw [← add_mul,Complex.add_conj]
      change ((g k).re : ℂ) * _ = _
      push_cast
      ring
    simp only [he]
    rw [integral_const_mul,integral_add (hi x) (hci x),h,hc,add_zero,mul_zero]
  have h2 := ae_zero_real hg.im fun x => by
    have he (k : Momentum) : ((RCLike.im (g k) : ℝ) : ℂ) * mFourier x (toFrequency k) =
        (2 * Complex.I)⁻¹ * (g k * mFourier x (toFrequency k) -
          starRingEnd ℂ (g k) * mFourier x (toFrequency k)) := by
      rw [← sub_mul,Complex.sub_conj]
      change ((g k).im : ℂ) * _ = _
      push_cast
      field_simp
    simp only [he]
    rw [integral_const_mul,integral_sub (hi x) (hci x),h,hc,sub_zero,mul_zero]
  filter_upwards [h1,h2] with k a b
  exact Complex.ext a b

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
