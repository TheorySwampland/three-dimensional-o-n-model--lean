module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Extend

/-! # Fixed-row limits of displaced insertions -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra
open Frequency Light.Plane
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)} {i : ℕ}
  (hν : IsFreeBoundaryState betaChi ν) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
/-- A fixed-row limit of an adjacent product persists after adding outer heat powers. -/
theorem zero_limit (X Y : operators Wave.Layer)
    (hXY : ∀ x y : Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, X.val (i, q) (Y.val (i, q) (restrict ν (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak ν W i X (rowWeak ν W i Y y)⟫_ℂ))
    (x y : Whole ν) (a b : ℕ) :
    Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, (transfer (step hν) (i, q) ^ a * X.val (i, q) *
        Y.val (i, q) * transfer (step hν) (i, q) ^ b) (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, (step hν ^ a * rowWeak ν W i X * rowWeak ν W i Y * step hν ^ b) y⟫_ℂ) := by
  have hZ (q : ℕ × ℕ) :
      ‖X.val (i, q) * Y.val (i, q)‖ ≤ X.property.choose * Y.property.choose :=
    (norm_mul_le _ _).trans (mul_le_mul (X.property.choose_spec (i, q))
      (Y.property.choose_spec (i, q)) (norm_nonneg _)
      ((norm_nonneg (X.val (i, q))).trans (X.property.choose_spec (i, q))))
  simpa only [mul_assoc] using
    outer_limit hν hW (fun q => X.val (i, q) * Y.val (i, q)) hZ
      (rowWeak ν W i X * rowWeak ν W i Y) hXY x y a b

private theorem inner_displaced {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A X Y : H →L[ℂ] H) (x y : H) (odd : Bool) (m L : ℕ) :
    ⟪x, displaced A X Y odd m L y⟫_ℂ =
      (∑ j ∈ Finset.range (100*m+1),
        (test odd m).coeff j * ⟪x, (A^(L-j) * X * A^j * Y * A^L) y⟫_ℂ) -
      (∑ j ∈ Finset.range (100*m+1),
        (Frequency.phase odd * (test odd m).coeff j) * ⟪x, (A^L * Y * A^j * X * A^(L-j)) y⟫_ℂ) := by
  simp only [displaced_sum, sub_apply, inner_sub_right, sum_apply, inner_sum, smul_apply, inner_smul_right]

include hW in
/-- The two adjacent-product limits supply the constant terms of the displaced polynomial. -/
theorem displaced_limit {B : Finset Sweep.Site} {X : operators Wave.Layer}
    (hX : rowOn W X i B) (Y : operators Wave.Layer)
    (hXY : ∀ x y : Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, X.val (i, q) (Y.val (i, q) (restrict ν (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak ν W i X (rowWeak ν W i Y y)⟫_ℂ))
    (hYX : ∀ x y : Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, Y.val (i, q) (X.val (i, q) (restrict ν (i, q) y))⟫_ℂ) W
      (𝓝 ⟪x, rowWeak ν W i Y (rowWeak ν W i X y)⟫_ℂ))
    (x y : Whole ν) (odd : Bool) (m L : ℕ) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i, q) x,
      displaced (transfer (step hν) (i, q)) (X.val (i, q)) (Y.val (i, q)) odd m L
        (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, displaced (step hν) (rowWeak ν W i X) (rowWeak ν W i Y) odd m L y⟫_ℂ) := by
  let A := step hν
  let T (q : ℕ × ℕ) := transfer A (i, q)
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  let P := rowWeak ν W i X
  let Q := rowWeak ν W i Y
  have hf (j : ℕ) : Tendsto (fun q : ℕ × ℕ =>
      ⟪R q x, (T q^(L-j) * X.val (i, q) * T q^j * Y.val (i, q) * T q^L) (R q y)⟫_ℂ) W
      (𝓝 ⟪x, (A^(L-j) * P * A^j * Q * A^L) y⟫_ℂ) := by
    obtain rfl | hj := j.eq_zero_or_pos
    · simpa only [pow_zero, mul_one] using zero_limit hν hW X Y hXY x y (L-0) L
    · exact forward_limit hν hW hX Y x y (L-j) L j hj
  have hr (j : ℕ) : Tendsto (fun q : ℕ × ℕ =>
      ⟪R q x, (T q^L * Y.val (i, q) * T q^j * X.val (i, q) * T q^(L-j)) (R q y)⟫_ℂ) W
      (𝓝 ⟪x, (A^L * Q * A^j * P * A^(L-j)) y⟫_ℂ) := by
    obtain rfl | hj := j.eq_zero_or_pos
    · simpa only [pow_zero, mul_one] using zero_limit hν hW Y X hYX x y L (L-0)
    · exact reverse_limit hν hW hX Y x y L (L-j) j hj
  have hfs := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hf j).const_mul ((test odd m).coeff j)
  have hrs := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hr j).const_mul (Frequency.phase odd * (test odd m).coeff j)
  simp only [inner_displaced]
  exact hfs.sub hrs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat
end
