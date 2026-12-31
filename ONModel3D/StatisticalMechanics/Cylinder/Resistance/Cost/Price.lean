module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition

/-! The three local terms paid by one representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open FixedCenter.Large.Spectrum (step)

variable {T : Type} [AddCommGroup T]

def price (h : ℝ) (p : Site →+ T) (m : T → ℝ) (P : T → T) (w : T → ℝ) (i : T) :=
  (m i * (w i - w (P i))) ^ 2 + h * w (P i) ^ 2 +
    ∑ j : Fin 3, (w (P i) - w (P (i + step p j))) ^ 2

theorem price_nonneg {h : ℝ} (hh : 0 ≤ h) (p : Site →+ T)
    (m : T → ℝ) (P : T → T) (w : T → ℝ) (i : T) : 0 ≤ price h p m P w i :=
  add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hh (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem total [Fintype T] (h : ℝ) (p : Site →+ T)
    (m D : T → ℝ) (P : T → T) (w : T → ℝ) :
    Radial.price h p m D P w = ∑ i, price h p m P w i / D i := rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
end
