module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.WeightedProfile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Slab

/-! Multiply all single-site radial laws without normalization and without
changing the independent angular variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Multi

theorem lineLaw_mul (w v : Profile) {g : unitInterval → ℝ} (hg : Continuous g)
    (he : ∀ u : unitInterval, v.val u.val = w.val u.val * g u) :
    lineLaw v = (lineLaw w).withDensity (fun u => ENNReal.ofReal (g u)) := by
  have hm : Measurable (fun u : unitInterval => ENNReal.ofReal (w.val u.val)) :=
    (w.property.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [lineLaw,lineLaw,← withDensity_mul _ hm hg.measurable.ennreal_ofReal]
  congr 1
  funext u
  rw [he,ENNReal.ofReal_mul (w.property.nonneg _ u.property)]
  rfl

variable {V : Type} [Fintype V] (w v : V → Profile) (g : V → unitInterval → ℝ)

theorem heightLaw_mul (hg : ∀ t, Continuous (g t)) (hp : ∀ t u, 0 ≤ g t u)
    (he : ∀ t, ∀ u : unitInterval, (v t).val u.val = (w t).val u.val * g t u) :
    heightLaw v = (heightLaw w).withDensity (fun u => ENNReal.ofReal (∏ t, g t (u t))) := by
  apply Measure.pi_eq
  intro S hs
  have hn (u : V → unitInterval) : 0 ≤ ∏ t, g t (u t) :=
    Finset.prod_nonneg fun _ _ => hp _ _
  have hc : Continuous (fun u : V → unitInterval => ∏ t, g t (u t)) :=
    continuous_finsetProd _ fun t _ => (hg t).comp (continuous_apply t)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (Filter.Eventually.of_forall hn),
    heightLaw,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg (fun t _ => integral_nonneg (hp t))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [lineLaw_mul (w t) (v t) (hg t) (he t),withDensity_apply _ (hs t),
    ofReal_integral_eq_lintegral_ofReal
      ((hg t).integrable_of_hasCompactSupport (.of_compactSpace _))
      (Filter.Eventually.of_forall (hp t))]

theorem integral_heightLaw_mul (hg : ∀ t, Continuous (g t)) (hp : ∀ t u, 0 ≤ g t u)
    (he : ∀ t, ∀ u : unitInterval, (v t).val u.val = (w t).val u.val * g t u)
    (F : (V → unitInterval) → ℝ) :
    (∫ u, F u ∂heightLaw v) = ∫ u, F u * ∏ t, g t (u t) ∂heightLaw w := by
  have hc : Continuous (fun u : V → unitInterval => ∏ t, g t (u t)) :=
    continuous_finsetProd _ fun t _ => (hg t).comp (continuous_apply t)
  rw [heightLaw_mul w v g hg hp he,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
    have hn : 0 ≤ ∏ t, g t (u t) := Finset.prod_nonneg (fun _ _ => hp _ _)
    dsimp only
    rw [ENNReal.toReal_ofReal hn,smul_eq_mul,mul_comm])

theorem integral_productLaw_mul (hg : ∀ t, Continuous (g t)) (hp : ∀ t u, 0 ≤ g t u)
    (he : ∀ t, ∀ u : unitInterval, (v t).val u.val = (w t).val u.val * g t u)
    {F : (V → Rotor) → ℝ} (hF : Continuous F) :
    (∫ ω, F ω ∂productLaw v) = ∫ ω, F ω * ∏ t, g t (ω t).1 ∂productLaw w := by
  have hc : Continuous (fun ω : V → Rotor => ∏ t, g t (ω t).1) :=
    continuous_finsetProd _ fun t _ => (hg t).comp (continuous_fst.comp (continuous_apply t))
  rw [integral_angles v hF,integral_heightLaw_mul w v g hg hp he,
    integral_angles w (F := fun ω => F ω * ∏ t, g t (ω t).1) (hF.mul hc)]
  simp only [angles,integral_mul_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
