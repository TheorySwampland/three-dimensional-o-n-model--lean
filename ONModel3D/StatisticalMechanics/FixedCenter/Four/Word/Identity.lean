module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Coefficient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace

/-! Elementary real and imaginary product identities for a circle graph
with arbitrary integer characters, oneaxis/branch.md, (6) and (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open MeasureTheory PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] (χ : E → XY.Charge V) {A B : E → ℝ}

theorem fourier_mono (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, A e ≤ B e) (p : XY.Charge V) :
    XY.fourier χ A p ≤ XY.fourier χ B p := by
  rw [XY.fourier_eq, XY.fourier_eq]
  exact XY.comparison χ hA hB 1 p 1

theorem integrable_test (A : E → ℝ) (p : XY.Charge V) :
    Integrable (fun θ => XY.re (p θ) * XY.angleWeight χ A 1 θ) (XY.product V) :=
  ((XY.continuous_re.comp (map_continuous p)).mul
    (XY.continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cosine_product (A : E → ℝ) (p q : XY.Charge V) :
    (∫ θ, XY.re (q θ) * (XY.re (p θ) * XY.angleWeight χ A 1 θ) ∂XY.product V) =
      (XY.coefficient χ A (p / q) + XY.coefficient χ A (p * q)) / 2 := by
  rw [XY.coefficient, XY.coefficient, ← integral_add (integrable_test χ A (p / q))
    (integrable_test χ A (p * q)), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change _ = (XY.re (p θ / q θ) * _ + XY.re (p θ * q θ) * _) / 2
  rw [XY.real_div, XY.real_mul]
  ring

theorem sine_product (A : E → ℝ) (p q : XY.Charge V) :
    (∫ θ, XY.im (q θ) * (XY.im (p θ) * XY.angleWeight χ A 1 θ) ∂XY.product V) =
      (XY.coefficient χ A (p / q) - XY.coefficient χ A (p * q)) / 2 := by
  rw [XY.coefficient, XY.coefficient, ← integral_sub (integrable_test χ A (p / q))
    (integrable_test χ A (p * q)), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change _ = (XY.re (p θ / q θ) * _ - XY.re (p θ * q θ) * _) / 2
  rw [XY.real_div, XY.real_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
