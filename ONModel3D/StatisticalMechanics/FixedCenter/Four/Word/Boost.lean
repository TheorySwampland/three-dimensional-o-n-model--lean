module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Differentiating an unnormalized Fourier coefficient in one coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram

variable {V E : Type} [DecidableEq E]

def boost (A : E → ℝ) (e : E) (x : ℝ) (i : E) := A i + if e = i then x else 0

theorem boost_zero (A : E → ℝ) (e : E) : boost A e 0 = A := by
  funext i
  simp [boost]

theorem le_boost (A : E → ℝ) (e : E) {x : ℝ} (hx : 0 ≤ x) (i : E) :
    A i ≤ boost A e x i := by
  unfold boost
  split <;> simp [hx]

variable [Fintype E] (χ : E → XY.Charge V)

theorem weight_boost (A : E → ℝ) (e : E) (x : ℝ) (θ : V → Circle) :
    XY.angleWeight χ (boost A e x) 1 θ =
      XY.angleWeight χ A 1 θ * Real.exp (x * XY.re (χ e θ)) := by
  simp only [XY.angleWeight, boost, Pi.one_apply, mul_one, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Real.exp_add]

variable [Fintype V]

theorem coefficient_deriv (A : E → ℝ) (e : E) (p : XY.Charge V) (x : ℝ) :
    HasDerivAt (fun t => XY.coefficient χ (boost A e t) p)
      ((XY.coefficient χ (boost A e x) (p / χ e) +
        XY.coefficient χ (boost A e x) (p * χ e)) / 2) x := by
  let W : C(V → Circle, ℝ) :=
    ⟨fun θ => XY.re (p θ) * XY.angleWeight χ A 1 θ,
      (XY.continuous_re.comp (map_continuous p)).mul (XY.continuous_angleWeight _ _ _)⟩
  let D : C(V → Circle, ℝ) := ⟨_, XY.continuous_re.comp (map_continuous (χ e))⟩
  rw [← cosine_product]
  simp only [XY.coefficient, weight_boost, ← mul_assoc (XY.re (p _))]
  exact Laplace.hasDerivAt_integral (XY.product V) W D x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
