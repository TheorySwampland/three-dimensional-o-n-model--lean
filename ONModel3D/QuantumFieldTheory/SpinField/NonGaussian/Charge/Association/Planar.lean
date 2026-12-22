module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction

/-! A first-coordinate monomial is positively correlated with any continuous
increasing function of the squared first coordinates. The sign sum keeps
the amplitude test fixed, even at the two endpoints of the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical Critical.AxialComparison MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped unitInterval InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ}
  (x y : E → V) {J : E → ℝ} {B : (V → ℝ) → ℝ}

private def markedMoment (J : E → ℝ) (z : Fin n → V) (B : (V → ℝ) → ℝ) : ℝ :=
  ∫ η, planarInsertion x y J z Fin.elim0 (planarCoords η) *
    B (fun i => (η i).val 0 ^ 2) ∂spinProduct 2 V

private theorem integral_markedMoment [DecidableEq V] (J : E → ℝ)
    (z : Fin n → V) (hc : Continuous B) :
    signCount V * markedMoment x y J z B =
      ∫ u, signReading x y J z u * B (fun i => (u i).val) * amplitudeWeight x y J u
        ∂Measure.pi fun _ => amplitudePrior := by
  let H (p : (V → ℝ) × (V → ℝ)) :=
    planarInsertion x y J z Fin.elim0 p * B (fun i => p.1 i ^ 2)
  have hH : Continuous H := (continuous_planarInsertion x y J z Fin.elim0).mul
    (hc.comp (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).pow 2))
  refine (integral_planar_average hH).trans ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have he (b c : V → Bool) :
      (fun i => (signedPair u b c).1 i ^ 2) = fun i => (u i).val :=
    funext (Amplitude.signed_sq u b)
  simp only [H,he,← Finset.sum_mul,sum_planarInsertion,signReading_empty,mul_one]
  rw [mul_right_comm]

/-- The marked sites may repeat and the amplitude test may have either sign. -/
theorem planar_amplitude_association (hJ : 0 ≤ J)
    (W : (V → Spin 2) → ℝ)
    (hw : ∀ η, W η = Real.exp (∑ e, J e * ⟪(η (x e)).val,(η (y e)).val⟫_ℝ))
    (z : Fin n → V) (hc : Continuous B) (hm : Monotone B) :
    (∫ η, (∏ j, (η (z j)).val 0) * W η ∂spinProduct 2 V) *
      (∫ η, B (fun i => (η i).val 0 ^ 2) * W η ∂spinProduct 2 V) ≤
    (∫ η, W η ∂spinProduct 2 V) *
      ∫ η, (∏ j, (η (z j)).val 0) * B (fun i => (η i).val 0 ^ 2) * W η
        ∂spinProduct 2 V := by
  classical
  have hw' : BlockPartition (amplitudeWeight x y J) :=
    (sign_block x y J hJ).combine (sign_block x y J hJ)
  have h : planarMoment x y J z Fin.elim0 * markedMoment x y J Fin.elim0 B ≤
      planarMoment x y J Fin.elim0 Fin.elim0 * markedMoment x y J z B := by
    apply le_of_mul_le_mul_left _ (pow_pos (signCount_pos V) 2)
    rw [sq, mul_mul_mul_comm, mul_mul_mul_comm (signCount V) (signCount V)]
    simp only [integral_planarMoment, integral_markedMoment x y J _ hc, signReading_empty,
      one_mul, mul_one]
    exact AmplitudeGrid.association amplitudePrior hw'.continuous
      (continuous_signReading x y J z)
      (hc.comp (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i)))
      (fun u => (hw'.pos u).le) hw'.lattice (monotone_signReading x y J hJ z)
      (fun _ _ huv => hm fun i => huv i)
  simp only [planarMoment,markedMoment,planarInsertion,planarWeight_inner,← hw,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul,mul_one,
    mul_right_comm _ (W _) (B _),mul_comm (W _) (B _)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
