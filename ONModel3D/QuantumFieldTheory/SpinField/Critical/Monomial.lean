module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Coordinate monomials under the product of sphere measures. A
monomial taking a negative value is odd under a product of coordinate
reflections, and hence integrates to zero. Repetitions are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {T : Type} {n : ℕ}

def monomial (l : Fin n → Fin N) (x : Fin n → T) (η : T → Spin N) : ℝ :=
  ∏ j, (η (x j)).val (l j)

theorem continuous_monomial (l : Fin n → Fin N) (x : Fin n → T) :
    Continuous (monomial l x) :=
  continuous_finsetProd _ fun j _ => (EuclideanSpace.proj (l j)).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply (x j)))

private def signFlip (r : ℝ) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if r < 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem signFlip_apply (r t : ℝ) :
    signFlip r t = (if r < 0 then (-1 : ℝ) else 1) * t := by
  by_cases hr : r < 0
  · rw [signFlip, ite_eq_left hr, ite_eq_left hr, neg_one_mul]
    rfl
  · rw [signFlip, ite_eq_right hr, ite_eq_right hr, one_mul]
    rfl

private theorem signFlip_self (r : ℝ) : signFlip r r = |r| := by
  rw [signFlip_apply]
  split
  · next h => rw [neg_one_mul, abs_of_neg h]
  · next h => rw [one_mul, abs_of_nonneg (not_lt.mp h)]

/-- The reference integral of any product of real spin components is
nonnegative. No density or surface integration formula is needed. -/
theorem integral_monomial_nonneg [Fintype T] (l : Fin n → Fin N) (x : Fin n → T) :
    0 ≤ ∫ η, monomial l x η ∂spinProduct N T := by
  by_cases h : ∀ η, 0 ≤ monomial l x η
  · exact integral_nonneg h
  push Not at h
  obtain ⟨ξ,hξ⟩ := h
  let U (t : T) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i => signFlip ((ξ t).val i)
  let R : (T → Spin N) ≃ₜ (T → Spin N) := Homeomorph.piCongrRight fun t => rotateSpin (U t)
  have hr : MeasurePreserving R (spinProduct N T) (spinProduct N T) :=
    measurePreserving_pi (fun _ : T => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun t => rotateSpin (U t)) (fun t => rotateSpin_measurePreserving (U t))
  have hv (η : T → Spin N) (t : T) (i : Fin N) :
      (R η t).val i = signFlip ((ξ t).val i) ((η t).val i) := rfl
  let s := ∏ j, if (ξ (x j)).val (l j) < 0 then (-1 : ℝ) else 1
  have hm (η : T → Spin N) : monomial l x (R η) = s * monomial l x η := by
    simp only [monomial, hv, signFlip_apply, Finset.prod_mul_distrib, s]
  have hs : s = -1 := by
    apply mul_right_cancel₀ hξ.ne
    rw [← hm, neg_one_mul, ← abs_of_neg hξ]
    simp only [monomial, hv, signFlip_self, Finset.abs_prod]
  have ht := hr.integral_comp R.measurableEmbedding (monomial l x)
  simp only [hm, hs, neg_one_mul, integral_neg] at ht
  exact (eq_zero_of_neg_eq ht).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
