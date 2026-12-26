module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Moment

/-! The final smoothing step at fixed interpolation time. The exceptional
set is read from the unsmoothed table, before adding the Gaussian noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open MeasureTheory Finset
open Heat (forecast read noise squareError)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b K h ρ σ : ℝ} {d : V → ℝ}
  {ν : Measure (V → ℝ)} [IsProbabilityMeasure ν]
  {g : (V → ℝ) → V → ℝ} {B : (V → ℝ) → Finset V}

theorem fine (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (hb : 0 < b) (L : ℝ) (hw : ∀ᵐ w ∂ν, w ∈ Set.Icc 0 d)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hh : 0 ≤ h) (hB : Measurable B)
    (hg : Measurable g) (hg' : ∀ w i, |g w i| ≤ 2*h) (hσ : 0 < σ) :
    |(∫ w, ∑ i, G u v J t b d (B w) w i * g w i ∂ν) -
        Replica.pairing ν (fun w => G u v J t b d (B w) w) g σ| ≤
      K / b * (ρ * Fintype.card V + ρ⁻¹ * Heat.predictionLoss ν id g σ) +
        4 * h / b * ((∫ w, price u v J (fun e => 2*t e) d L w ∂ν) +
          L * (∫ w, ((B w).card : ℝ) ∂ν) +
          Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K)) := by
  have hF := Mark.integrable_G hn t hb hw hB
  let f := forecast ν id g σ
  let Z := ν.prod (noise V)
  let T := Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K)
  let P := price u v J (fun e => 2*t e) d L
  have hf := (Heat.continuous_forecast ν measurable_id hg hg' hσ).measurable
  have hf' := Heat.forecast_bound ν measurable_id hg' hσ
  have hi := Heat.integrable_squareError ν measurable_id hg hf hg' hf' σ
  have hp : Integrable P ν := integrable_price hn hd _ _ hw
  have hc : Integrable (fun w => ((B w).card : ℝ)) ν := integrable_card hB
  have h1 := ((integrable_const (μ := Z) (ρ * Fintype.card V)).add (hi.const_mul ρ⁻¹))
  have h2 := ((hp.add (hc.const_mul L)).add (integrable_const T)).comp_fst (noise V)

  rw [pairing_difference (F := fun w => G u v J t b d (B w) w) hF hg hg' hσ]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((h1.const_mul (K / b)).add (h2.const_mul (4*h / b))) ?_).trans_eq ?_
  · filter_upwards [(measurePreserving_fst (ν := noise V)).quasiMeasurePreserving.ae hw] with z hz
    exact fine_point hn hd t hb (B z.1) L hz hK hρ hh (hg' z.1) (hf' (read id σ z))
  · change (∫ z, K/b * (ρ * Fintype.card V +
        ρ⁻¹ * squareError (g z.1) (f (read id σ z))) +
      4*h/b * (P z.1 + L * (B z.1).card + T) ∂ν.prod (noise V)) = _
    erw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (hi.const_mul _), integral_const_mul ρ⁻¹,
      integral_fun_fst (fun w => P w + L * (B w).card + T),
      integral_add (hp.add (hc.const_mul _)) (integrable_const T),
      integral_add hp (hc.const_mul _), integral_const_mul L]
    simp only [integral_const, probReal_univ, one_smul]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
