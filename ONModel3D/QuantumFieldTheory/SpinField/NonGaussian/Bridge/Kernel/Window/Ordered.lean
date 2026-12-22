module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite
import Mathlib.Algebra.QuadraticDiscriminant

/-! The two-visit estimate with the geometric mean kept, as in
`xy-threshold/separation.md` (9). The coefficient of the first order
is one when the opposite order is negligible. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

open StatisticalMechanics.PhaseDiagram XY

private theorem optimize {a b L M t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ a*L*(r*r) + (a*M+L*b-t)*r + b*M) :
    t ≤ (Real.sqrt (a*M) + Real.sqrt (L*b))^2 := by
  have he : (Real.sqrt (a*M) + Real.sqrt (L*b))^2 =
      a*M + L*b + 2*Real.sqrt (a*M)*Real.sqrt (L*b) := by
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  rcases le_total t (a*M+L*b) with hl|hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  have hn (r : ℝ) : 0 ≤ a*L*(r*r) + (a*M+L*b-t)*r + b*M := by
    rcases le_total 0 r with hr|hr
    · exact h _ hr
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) hr)) (by positivity)
  have hu := discrim_le_zero hn
  unfold discrim at hu
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [hu]

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {J : E → ℝ} {P : Charge I} {i j : I} {B : I → I → ℝ}

private theorem scalar {a b L M t f r : ℝ} (hf : 0 < f)
    (h : 0 ≤ r^2 * (a*f)^2 + 1^2 * (b*f)^2 + (r*a+b)^2 * f^2 +
      2*1*r * ((a*b-t)*f^2) - 2*r*(r*a+b) * ((a-L)*f^2) - 2*1*(r*a+b) * ((b-M)*f^2)) :
    0 ≤ a*L*(r*r) + (a*M+L*b-t)*r + b*M := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 2*f^2 by positivity)
  linarith only [h]

theorem Joint.ordered (h : Joint g J P i j B) (hJ : ∀ e, 0 ≤ J e)
    (hp : 0 < fourier g.charge J P) (x y : I) :
    let K := Switch.background g J P
    B x y ≤ (Real.sqrt (K i x * K x y * K y j) +
      Real.sqrt (K i y * K y x * K x j))^2 := by
  let K := Switch.background g J P
  let a := K i x
  let b := K x j
  have hk : ∀ u v, 0 ≤ K u v := Switch.background_nonneg g hJ P
  have ha : 0 ≤ a := hk _ _
  have hb : 0 ≤ b := hk _ _
  dsimp only
  rw [mul_assoc (Switch.background g J P i x)]
  apply optimize ha hb (mul_nonneg (hk i y) (hk y x)) (mul_nonneg (hk x y) (hk y j))
  intro r hr
  have diag (v w) : Switch.Mass g J
      (piece g J y (P * evaluation v / evaluation w) (P * evaluation v / evaluation w) [])
      ((K v w * fourier g.charge J P)^2) := by
    rw [show K v w * fourier g.charge J P = fourier g.charge J (P * evaluation v / evaluation w)
      from div_mul_cancel₀ _ hp.ne']
    exact mass_diag g hJ y _
  have h₁ := (diag i x).const_mul (r^2)
  have h₂ := (diag x j).const_mul (1^2)
  have h₃ := (mass_diag g hJ y P).const_mul ((r*a+b)^2)
  have h₄ := (mass_visit_miss hJ hp x y (h x y)).const_mul (2*1*r)
  have h₅ := (mass_miss g hJ y P hp i x).const_mul (2*r*(r*a+b))
  have h₆ := (mass_miss g hJ y P hp x j).const_mul (2*1*(r*a+b))
  have hs := ((((h₁.add h₂).add h₃).add h₄).sub h₅).sub h₆
  exact scalar hp (hs.nonneg hJ (fun d => piece_direction g hJ d y i j x _ _ _
    zero_le_one hr (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
