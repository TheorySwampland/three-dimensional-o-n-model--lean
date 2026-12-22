module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Square
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Cancel

/-! The two-visit estimate for an arbitrary charge background. The two
possible orders enter the same second moment. No positivity of a
shifted Fourier coefficient is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {J : E → ℝ} {P : Charge I} {i j : I} {B : I → I → ℝ}

private theorem normalized_diag (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (y : I)
    (hp : 0 < fourier g.charge J P) (i j : I) :
    Switch.Mass g J (piece g J y (P * evaluation i / evaluation j)
      (P * evaluation i / evaluation j) [])
      ((Switch.background g J P i j * fourier g.charge J P)^2) := by
  rw [Switch.background,div_mul_cancel₀ _ hp.ne']
  exact mass_diag g hJ y _

private theorem quadratic {a b L M f t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : 0 < f) (ht : t ≤ a*b)
    (h : 0 ≤ b^2 * (a*f)^2 + a^2 * (b*f)^2 + 4*a^2*b^2 * f^2 +
      2*a*b * ((a*b-t)*f^2) - 4*a*b^2 * ((a-L)*f^2) - 4*a^2*b * ((b-M)*f^2)) :
    t ≤ 2 * (a*M + L*b) := by
  rcases (mul_nonneg ha hb).eq_or_lt with he|he
  · exact (ht.trans_eq he.symm).trans (by positivity)
  have hpos : 0 < 2 * (a*b) * f^2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h]

theorem Joint.two (h : Joint g J P i j B) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (x y : I) :
    let K := Switch.background g J P
    B x y ≤ 2 * (K i x * K x y * K y j + K i y * K y x * K x j) := by
  let K := Switch.background g J P
  let a := K i x
  let b := K x j
  have hk : ∀ u v, 0 ≤ K u v := Switch.background_nonneg g hJ P
  have h₁ := (normalized_diag g hJ y hp i x).const_mul (b^2)
  have h₂ := (normalized_diag g hJ y hp x j).const_mul (a^2)
  have h₃ := (mass_diag g hJ y P).const_mul (4*a^2*b^2)
  have h₄ := (mass_visit_miss hJ hp x y (h x y)).const_mul (2*a*b)
  have h₅ := (mass_miss g hJ y P hp i x).const_mul (4*a*b^2)
  have h₆ := (mass_miss g hJ y P hp x j).const_mul (4*a^2*b)
  have hs := ((((h₁.add h₂).add h₃).add h₄).sub h₅).sub h₆
  have hm := hs.nonneg hJ (fun d =>
    piece_square g hJ d y i j x _ _ _ (hk i x) (hk x j))
  have hbound := quadratic (hk i x) (hk x j) (mul_nonneg (hk i y) (hk y x))
    (mul_nonneg (hk x y) (hk y j)) hp (h.le_visit hJ hp x y) hm
  exact hbound.trans_eq (by dsimp only [K]; ring)

/-- The weighted second moment bound on a finite graph with arbitrary
nonnegative couplings. This includes repeated marks and zero-length trails. -/
theorem finite_weighted (g : Graph I E) (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i j : I) :
    Weighted (Switch.background g J P) i j := by
  obtain ⟨B,hB⟩ := exists_joint g hJ P hp i j
  exact (hB.variance hJ hp).weighted (Switch.background_nonneg g hJ P _ _) (hB.two hJ hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
