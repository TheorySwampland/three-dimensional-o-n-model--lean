module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import MaximalCorrelation.Covariance

/-! Two entries of a symmetric positive semidefinite kernel give a
nonnegative quadratic for every real coefficient, including when
one or both diagonal entries vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {I : Type} {K : I → I → ℝ}

private theorem quadratic (hp : Gram.PSD K) (hs : ∀ i j, K i j = K j i)
    (x y : I) (t : ℝ) : 0 ≤ K x x * (t * t) + 2 * K x y * t + K y y := by
  have h := hp (Fin 2) ![x,y] ![t,1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hs y x] at h
  linarith only [h]

theorem cauchy (hp : Gram.PSD K) (hs : ∀ i j, K i j = K j i) (x y : I) :
    (K x y)^2 ≤ K x x * K y y :=
  sq_le_of_quadratic (quadratic hp hs x y)

theorem cauchy_bound (hp : Gram.PSD K) (hs : ∀ i j, K i j = K j i) (x y : I)
    {a b : ℝ} (ha : K x x ≤ a) (hb : K y y ≤ b) : |K x y| ≤ a + b := by
  rw [abs_le]
  constructor <;> linarith only [ha, hb, quadratic hp hs x y 1, quadratic hp hs x y (-1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
