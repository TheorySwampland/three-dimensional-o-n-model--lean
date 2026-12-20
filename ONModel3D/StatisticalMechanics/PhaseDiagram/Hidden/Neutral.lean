module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Joint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Mean

/-! Neutral readings for the selection of the planar direction in
embedding/charge-axis.md, lines 19–22. Matching powers cancel the
rotation. Complex conjugation preserves the remaining real part. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open scoped ComplexConjugate
open QuantumFieldTheory.SpinField.Critical.Activation (pr)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {A : C(SpinConfiguration N,ℂ)}
  {σ τ : SpinConfiguration N}

theorem IsAverage.rotate (hA : IsAverage i j A) (a : Circle)
    (he : ∀ x, coord i j (τ x) = (a : ℂ) * coord i j (σ x)) :
    A τ = (a : ℂ) * A σ :=
  hA.equivariance (LinearMap.mul ℝ ℂ (a : ℂ)) he

theorem IsAverage.conjugate (hA : IsAverage i j A) (a : Circle)
    (he : ∀ x, coord i j (τ x) = (a : ℂ) * conj (coord i j (σ x))) :
    A τ = (a : ℂ) * conj (A σ) :=
  hA.equivariance ((LinearMap.mul ℝ ℂ (a : ℂ)).comp Complex.conjAe.toLinearEquiv.toLinearMap) he

theorem IsAverage.invariant_sq (hA : IsAverage i j A) :
    Invariant i j (fun σ => ‖A σ‖^2) := by
  rintro σ τ _ a (hr | hc) <;> dsimp only
  · rw [hA.rotate a hr,norm_mul,Circle.norm_coe,one_mul]
  · rw [hA.conjugate a hc,norm_mul,Circle.norm_coe,one_mul,Complex.norm_conj]

private theorem cancel_rotation (a : Circle) (l : ℕ) (w z : ℂ) :
    ((a : ℂ)^l * w) * conj (((a : ℂ) * z)^l) = w * conj (z^l) := by
  rw [mul_pow,map_mul,mul_mul_mul_comm,Complex.mul_conj',norm_pow,Circle.norm_coe]
  simp

theorem continuous_neutral (A : C(SpinConfiguration N,ℂ)) (l : ℕ)
    {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
    Continuous (fun σ => (F σ * conj ((A σ)^l)).re) :=
  Complex.continuous_re.comp (hF.mul (Complex.continuous_conj.comp (A.continuous.pow l)))

theorem IsAverage.invariant_neutral_of_charge (hA : IsAverage i j A) (l : ℕ)
    {F : SpinConfiguration N → ℂ}
    (hrot : ∀ σ τ, pr i j σ = pr i j τ → ∀ a : Circle,
      (∀ x, coord i j (τ x) = (a : ℂ) * coord i j (σ x)) → F τ = (a : ℂ)^l * F σ)
    (hconj : ∀ σ τ, pr i j σ = pr i j τ → ∀ a : Circle,
      (∀ x, coord i j (τ x) = (a : ℂ) * conj (coord i j (σ x))) →
        F τ = (a : ℂ)^l * conj (F σ)) :
    Invariant i j (fun σ => (F σ * conj ((A σ)^l)).re) := by
  rintro σ τ hp a (hr | hc) <;> dsimp only
  · rw [hrot σ τ hp a hr,hA.rotate a hr,cancel_rotation]
  · rw [hconj σ τ hp a hc,hA.conjugate a hc,cancel_rotation,
      ← map_pow (starRingEnd ℂ) (A σ) l,← map_mul (starRingEnd ℂ),Complex.conj_re]

theorem IsAverage.invariant_neutral (hA : IsAverage i j A) (l : ℕ) :
    Invariant i j (fun σ => ((sample i j σ)^l * conj ((A σ)^l)).re) := by
  refine hA.invariant_neutral_of_charge l (F := fun σ => (sample i j σ)^l) ?_ ?_
  · intro σ τ _ a h
    rw [sample,sample,h 0,mul_pow]
  · intro σ τ _ a h
    rw [sample,sample,h 0,mul_pow,map_pow]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
