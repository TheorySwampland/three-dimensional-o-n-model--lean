module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Sphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The moments of the vector model as mixtures over the transverse unit balls, with
Lebesgue measure and the squared radius one at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E) {N : ℕ+} {i j : Fin N}

/-- The inverse volume of one transverse unit ball. -/
def scale (i j : Fin N) : ℝ≥0∞ := (volume (Metric.closedBall (0 : Transverse i j) 1))⁻¹

theorem scale_ne_zero (i j : Fin N) : scale i j ≠ 0 :=
  ENNReal.inv_ne_zero.mpr measure_closedBall_lt_top.ne

theorem scale_ne_top (i j : Fin N) : scale i j ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (Metric.measure_closedBall_pos _ _ one_pos).ne'

theorem disc_map (i j : Fin N) : (discLaw i j).map Subtype.val =
    scale i j • volume.restrict (Metric.closedBall (0 : Transverse i j) 1) := by
  rw [discLaw, Measure.map_smul, discVolume, map_comap_subtypeVal measurableSet_closedBall]
  · rfl
  · exact measurable_subtypeVal.aemeasurable

/-- The transverse parts of independent uniform spins have a uniform law. -/
theorem lintegral_disc {G : (I → Transverse i j) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, G (fun x => (u x).val) ∂discProduct i j I =
      scale i j ^ Fintype.card I * ∫⁻ τ, (inside 1).indicator G τ := by
  let ν : Measure (Transverse i j) := (discLaw i j).map Subtype.val
  have hν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hp : MeasurePreserving (fun (u : I → Disc i j) x => (u x).val) (discProduct i j I)
      (Measure.pi fun _ => ν) := measurePreserving_pi (fun _ => discLaw i j) (fun _ => ν)
    fun _ => ⟨measurable_subtypeVal, rfl⟩
  let S : I → Set (Transverse i j) := fun _ => Metric.closedBall 0 1
  have hs : Measure.pi (fun _ : I => ν) =
      scale i j ^ Fintype.card I • (volume : Measure (I → Transverse i j)).restrict (univ.pi S) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← pi_inter_distrib,
      volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    change _ = (discLaw i j).map Subtype.val (s x)
    rw [disc_map, smul_apply, Measure.restrict_apply (hs x), smul_eq_mul]
  have hb : (univ.pi S : Set (I → Transverse i j)) =ᵐ[volume] inside 1 := by
    have he : (inside 1 : Set (I → Transverse i j)) = univ.pi fun _ => Metric.ball 0 1 := by
      ext τ
      simp only [inside, mem_ofPred_eq, Pi.one_apply, mem_univ_pi, Metric.mem_ball, dist_zero_right]
      exact forall_congr' fun x => sq_lt_one_iff₀ (norm_nonneg _)
    rw [he, volume_pi]
    refine Measure.ae_eq_set_pi fun x _ => ?_
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Metric.closedBall_sdiff_ball]
      exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero
    · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  have hm : MeasurableSet (inside 1 : Set (I → Transverse i j)) := by
    simp only [inside, ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_lt ((measurable_pi_apply x).norm.pow_const 2) measurable_const
  rw [hp.lintegral_comp hG, hs, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_congr_set hb, ← lintegral_indicator hm]

/-- The weight of the transverse configuration, with a test `H`. -/
def tilt (H : (I → Transverse i j) → ℝ) (τ : I → Transverse i j) : ℝ≥0∞ :=
  ENNReal.ofReal (H τ * Real.exp (drift g τ))

omit [Fintype I] in
theorem measurable_tilt [Countable I] {H : (I → Transverse i j) → ℝ} (hH : Continuous H) :
    Measurable (tilt g H) :=
  ((hH.mul (Real.continuous_exp.comp (continuous_drift g))).measurable).ennreal_ofReal

/-- The unnormalized moment of a polynomial of the planar coordinates and a test of the
transverse ones. -/
def moment (h : i ≠ j) (H : (I → Transverse i j) → ℝ) (f : Poly I) : ℝ :=
  let _ := h
  ∫ σ, (planar (fun x => coord i j (σ x)) f).re * H (fun x => (spinProj i j (σ x)).val) *
    Real.exp (spinEnergy g σ) ∂spinProduct N I

variable {H : (I → Transverse i j) → ℝ}

theorem moment_disc (h : i ≠ j) (hH : Continuous H) (f : Poly I) :
    moment g h H f = ∫ u, H (fun x => (u x).val) * Real.exp (drift g fun x => (u x).val) *
      (value g f (radius u)).toReal ∂discProduct i j I := by
  have hc : Continuous fun σ : I → Spin N => (planar (fun x => coord i j (σ x)) f).re *
      H (fun x => (spinProj i j (σ x)).val) * Real.exp (spinEnergy g σ) :=
    ((Complex.continuous_re.comp ((continuous_planar f).comp (continuous_pi fun x =>
      (continuous_coord i j).comp (continuous_apply x)))).mul (hH.comp (continuous_pi fun x =>
        continuous_subtypeVal.comp ((continuous_spinProj i j).comp (continuous_apply x))))).mul
      (Real.continuous_exp.comp (continuous_spinEnergy g))
  rw [moment, integral_joined I h hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change (∫ z, _ ∂XY.product I) = H (fun x => (u x).val) *
    Real.exp (drift g fun x => (u x).val) * (value g f (radius u)).toReal
  rw [← integral_planar, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hz : (fun x => coord i j (joined I h (u, z) x)) =
      fun x => (Real.sqrt (radius u x) : ℂ) * (z x : ℂ) := by
    funext x
    exact coord_joinSpin h (u x) (z x)
  have hs : (fun x => (spinProj i j (joined I h (u, z) x)).val) = fun x => (u x).val := by
    funext x
    exact congrArg Subtype.val (spinProj_joinSpin h (u x) (z x))
  change (planar (fun x => coord i j (joined I h (u, z) x)) f).re *
    H (fun x => (spinProj i j (joined I h (u, z) x)).val) * Real.exp (spinEnergy g _) = _
  rw [hz, hs, energy_joined]
  ring

theorem moment_nonneg (h : i ≠ j) (hH : Continuous H) (h₀ : 0 ≤ H) (f : Poly I) :
    0 ≤ moment g h H f := by
  rw [moment_disc g h hH]
  exact integral_nonneg fun u => mul_nonneg (mul_nonneg (h₀ _) (Real.exp_pos _).le)
    ENNReal.toReal_nonneg

/-- The moments of the vector model are mixtures of planar tables. -/
theorem moment_blend (h : i ≠ j) (hH : Continuous H) (h₀ : 0 ≤ H) (f : Poly I) :
    ENNReal.ofReal (moment g h H f) =
      scale i j ^ Fintype.card I * blend volume (tilt g H) (value g f) 1 := by
  have hv : Continuous fun u : I → Disc i j => fun x => (u x).val :=
    continuous_pi fun x => continuous_subtypeVal.comp (continuous_apply x)
  have hc : Continuous fun u : I → Disc i j => H (fun x => (u x).val) *
      Real.exp (drift g fun x => (u x).val) * (value g f (radius u)).toReal :=
    ((hH.comp hv).mul (Real.continuous_exp.comp ((continuous_drift g).comp hv))).mul
      ((continuous_value g f).comp (continuous_radius i j))
  rw [moment_disc g h hH, ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Filter.Eventually.of_forall fun u => mul_nonneg (mul_nonneg (h₀ _) (Real.exp_pos _).le)
      ENNReal.toReal_nonneg)]
  let G (τ : I → Transverse i j) : ℝ≥0∞ := tilt g H τ * value g f (rest 1 τ)
  have hG : Measurable G := (measurable_tilt g hH).mul ((measurable_value g f).comp
    (measurable_pi_iff.mpr fun x => measurable_const.sub
      ((measurable_pi_apply x).norm.pow_const 2)))
  refine Eq.trans (lintegral_congr fun u => ?_) (lintegral_disc hG)
  rw [ENNReal.ofReal_mul (mul_nonneg (h₀ _) (Real.exp_pos _).le),
    ENNReal.ofReal_toReal (value_ne_top _ _ _)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
