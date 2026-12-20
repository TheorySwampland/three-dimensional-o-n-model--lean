module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment

/-! The two coordinate monomials have nonpositive covariance. This
finite graph statement uses neither translation invariance nor a
particular choice of boundary geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped unitInterval InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E] {n m : ℕ}
  (x y : E → V) {J : E → ℝ}

theorem planarMoment_le (hJ : 0 ≤ J) (z : Fin n → V) (w : Fin m → V) :
    planarMoment x y J Fin.elim0 Fin.elim0 * planarMoment x y J z w ≤
      planarMoment x y J z Fin.elim0 * planarMoment x y J Fin.elim0 w := by
  classical
  have hz : BlockPartition (amplitudeWeight x y J) :=
    (sign_block x y J hJ).combine (sign_block x y J hJ)
  have h := AmplitudeGrid.opposite amplitudePrior hz.continuous
    (continuous_signReading x y J z) ((continuous_signReading x y J w).comp continuous_otherBlock)
    (fun u => (hz.pos u).le) hz.lattice (monotone_signReading x y J hJ z)
    ((monotone_signReading x y J hJ w).comp_antitone antitone_otherBlock)
  apply le_of_mul_le_mul_left _ (pow_pos (signCount_pos V) 2)
  rw [sq,mul_mul_mul_comm,mul_mul_mul_comm (signCount V) (signCount V)
    (planarMoment x y J z Fin.elim0)]
  simp only [integral_planarMoment,signReading_empty,one_mul,mul_one]
  exact h

theorem planar_integral_comparison (hJ : 0 ≤ J)
    (W : (V → Spin 2) → ℝ)
    (hw : ∀ η, W η = Real.exp (∑ e, J e * ⟪(η (x e)).val,(η (y e)).val⟫_ℝ))
    (z : Fin n → V) (w : Fin m → V) :
    (∫ η, W η ∂spinProduct 2 V) *
      (∫ η, (∏ i, (η (z i)).val 0) * (∏ j, (η (w j)).val 1) * W η ∂spinProduct 2 V) ≤
      (∫ η, (∏ i, (η (z i)).val 0) * W η ∂spinProduct 2 V) *
        ∫ η, (∏ j, (η (w j)).val 1) * W η ∂spinProduct 2 V := by
  have h := planarMoment_le x y hJ z w
  simp only [planarMoment,planarInsertion,planarWeight_inner,← hw,
    Finset.univ_eq_empty,Finset.prod_empty,one_mul,mul_one] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
