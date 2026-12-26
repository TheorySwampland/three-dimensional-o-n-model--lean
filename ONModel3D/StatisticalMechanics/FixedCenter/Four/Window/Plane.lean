module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Point
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Density

/-! A single plane, with the shift on the source side. This factor
includes division by the ordinary bond, so that its average gives the
relative change of the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

def plane (β s a : ℝ) (A D C Z W : ℂ) :=
  Normal.center β (-a) D A C * Normal.branch s (-a) A C Z * Normal.branch s 0 D C W *
    Complex.exp (-(β:ℂ) * Normal.dot 0 A D)

def ratio (β a : ℝ) (A D : ℂ) :=
  Complex.exp ((β:ℂ) * (Normal.dot a A D - Normal.dot 0 A D))

theorem ratio_zero (β : ℝ) (A D : ℂ) : ratio β 0 A D = 1 := by simp [ratio]

theorem plane_tilt (β s a : ℝ) (A D C Z W : ℂ) :
    plane β s a A D C Z W = plane β s 0 A D C Z W * Endpoint.q a A C Z := by
  unfold plane Endpoint.q
  rw [Normal.combine_left, Normal.combine_left]
  simp only [← Complex.exp_add, Normal.dot_neg]
  rw [show Normal.dot 0 (C * Z) A = Normal.dot 0 A (C * Z) from by
    simpa only [neg_zero] using Normal.dot_neg 0 (C * Z) A]
  congr 1
  ring

theorem plane_split (β s a : ℝ) (A D C Z W : ℂ) :
    plane β s a A D C Z W =
      Complex.exp (Normal.dot (-a) (C * Z) A - (((β + s * ‖C‖^2) * ‖A‖^2/2 : ℝ) : ℂ)) *
      Complex.exp (Normal.dot 0 (C * W) D - (((β + s * ‖C‖^2) * ‖D‖^2/2 : ℝ) : ℂ)) *
      Complex.exp (-(β:ℂ) * Normal.dot 0 A D) := by
  rw [plane, Normal.combine_left, Normal.dot_neg, ← Complex.exp_add _ (Normal.dot _ _ _ - _)]
  congr 2
  push_cast
  ring

theorem center_zero (hβ : 0 < β) (A D C : ℂ) :
    Normal.center β 0 D A C * Complex.exp (-(β:ℂ) * Normal.dot 0 A D) =
      (Fill.likelihood β ((β:ℂ) * (A+D)) C : ℂ) := by
  have h := Normal.pdf_center hβ A D C
  rw [show Normal.center β 0 D A C = Normal.center β 0 A D C by
    rw [Normal.center, Normal.center, add_comm (Normal.dot 0 C D), add_comm (‖D‖^2)]]
  rw [Fill.likelihood, Complex.ofReal_div, eq_div_iff
    (Complex.ofReal_ne_zero.mpr (Normal.pdf_pos hβ 0 C).ne')]
  rw [mul_right_comm, mul_comm _ (Normal.pdf _ _ _ : ℂ), ← h, mul_assoc,
    ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]

theorem plane_zero (hβ : 0 < β) (s : ℝ) (A D C Z W : ℂ) :
    plane β s 0 A D C Z W =
      ((Fill.likelihood β ((β:ℂ) * (A+D)) C *
        (Polar.tilt s (A * conj C) Z * Polar.tilt s (D * conj C) W) : ℝ) : ℂ) := by
  rw [plane, neg_zero, Complex.ofReal_mul, Complex.ofReal_mul,
    Polar.tilt_branch, Polar.tilt_branch, ← center_zero hβ]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
