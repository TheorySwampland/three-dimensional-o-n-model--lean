module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Selection

/-!
# The bad shear parameters of two projected differences

Three small values of a quadratic force all three coefficients to be
small. For the dot product of two sheared vectors this contradicts the
exact identity for the product of the Euclidean lengths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Shear

variable {A B C a b c δ ε : ℝ}

private def quadratic (A B C x : ℝ) := A*x^2 + B*x + C

private theorem secant (hd : δ ≤ |a-b|)
    (ha : |quadratic A B C a| ≤ ε) (hb : |quadratic A B C b| ≤ ε) :
    δ * |A * (a+b) + B| ≤ 2 * ε := by
  refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
  rw [← abs_mul, show (a-b) * (A * (a+b) + B) =
    quadratic A B C a - quadratic A B C b by unfold quadratic; ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem small_coefficients (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : δ ≤ |a-b|) (hac : δ ≤ |a-c|) (hbc : δ ≤ |b-c|)
    (hu : |A*a^2+B*a+C| ≤ ε) (hv : |A*b^2+B*b+C| ≤ ε)
    (hw : |A*c^2+B*c+C| ≤ ε) :
    δ^2 * (|2*A-C| + |B|) ≤ 33 * ε := by
  have hε := (abs_nonneg _).trans hu
  have h₁ := secant hab (A := A) (B := B) (C := C) hu hv
  have h₂ := secant hac (A := A) (B := B) (C := C) hu hw
  have hA : δ^2 * |A| ≤ 4 * ε := by
    calc
      _ = δ * (δ * |A|) := by ring
      _ ≤ δ * (|b-c| * |A|) := by gcongr
      _ = δ * |(A * (a+b) + B) - (A * (a+c) + B)| := by
        rw [← abs_mul]; congr 2; ring
      _ ≤ δ * (|A * (a+b) + B| + |A * (a+c) + B|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hδ.le
      _ ≤ _ := by linarith only [h₁, h₂]
  have hB : δ^2 * |B| ≤ 10 * ε := by
    have h₃ : |B| ≤ |A * (a+b) + B| + |A| * 2 := by
      have h₄ : |a+b| ≤ 2 := by rw [abs_of_nonneg (add_nonneg ha.1 hb.1)]; linarith [ha.2, hb.2]
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)))
      rw [← abs_mul]
      simpa only [add_sub_cancel_left] using abs_sub (A * (a+b) + B) (A * (a+b))
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg δ), hA,
      mul_le_mul_of_nonneg_left h₁ hδ.le, mul_le_mul_of_nonneg_right hδ' hε]
  have hC : δ^2 * |C| ≤ 15 * ε := by
    have h₃ : |C| ≤ ε + (|A| + |B|) := by
      have h₄ : |A*a^2 + B*a| ≤ |A| + |B| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha.1 2), abs_of_nonneg ha.1]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ha.1 ha.2))
          (mul_le_of_le_one_right (abs_nonneg _) ha.2)
      simpa only [add_sub_cancel_left] using
        (abs_sub (A*a^2+B*a+C) (A*a^2+B*a)).trans (add_le_add hu h₄)
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg δ), hA, hB,
      mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδ' (n := 2)) hε]
  have h₃ : |2*A-C| ≤ 2 * |A| + |C| := by
    simpa only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using abs_sub (2*A) C
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg δ), hA, hB, hC]

/-- The Euclidean length of a planar projection. -/
def length (t x : ℝ) : ℝ := Real.sqrt (t^2 + x^2)

theorem length_sq (t x : ℝ) : length t x ^ 2 = t^2 + x^2 :=
  Real.sq_sqrt (by positivity)

theorem length_nonneg (t x : ℝ) : 0 ≤ length t x :=
  Real.sqrt_nonneg _

theorem length_first (t x : ℝ) : |t| ≤ length t x := by
  apply le_of_sq_le_sq _ (length_nonneg ..)
  rw [sq_abs, length_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem length_second (t x : ℝ) : |x| ≤ length t x := by
  simpa only [length, add_comm] using length_first x t

theorem length_mul (t x u y : ℝ) :
    length t x * length u y ≤ |2*(t*u)-(t*u+x*y)| + |t*y+x*u| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, length_sq, length_sq, add_sq, sq_abs, sq_abs]
  linarith only [mul_nonneg (abs_nonneg (2*(t*u)-(t*u+x*y))) (abs_nonneg (t*y+x*u))]

/-- At most two points of a separated real grid can have a sheared
dot product too small compared with the original lengths. -/
theorem sparse_dot {γ r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hδ : 0 < δ) (hδ' : r * δ ≤ 1) (hg : 1320 * γ < (r * δ)^2)
    (t x u y : ℝ) :
    Sparse δ (fun a =>
      40 * γ * (length t x * length u y) ≤ |t*u + (x+r*a*t)*(y+r*a*u)|) := by
  intro a ha b hb c _ hab hac hbc ea eb ec
  let f (v : ℝ) := t*u * v^2 + (t*y+x*u) * v + (t*u+x*y)
  let L := length t x * length u y
  have h (v : ℝ) : f (r*v) = t*u + (x+r*v*t)*(y+r*v*u) := by unfold f; ring
  have hh {v w : ℝ} (hw : δ ≤ |v-w|) : r * δ ≤ |r*v - r*w| := by
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hw hr.le
  have hi {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : r*v ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.le hv.1, (mul_le_of_le_one_right hr.le hv.2).trans hr'⟩
  have he := small_coefficients (mul_pos hr hδ) hδ' (hi ha) (hi hb)
    (hh hab) (hh hac) (hh hbc) (A := t*u) (B := t*y+x*u) (C := t*u+x*y)
    (ε := 40 * γ * L) ((congrArg abs (h a)).trans_le (not_le.mp ea).le)
    ((congrArg abs (h b)).trans_le (not_le.mp eb).le)
    ((congrArg abs (h c)).trans_le (not_le.mp ec).le)
  have hL : 0 < L := by
    refine lt_of_le_of_ne (mul_nonneg (length_nonneg ..) (length_nonneg ..)) ?_
    intro hz
    exact ea ((mul_eq_zero_of_right _ hz.symm).trans_le (abs_nonneg _))
  have hle := (mul_le_mul_of_nonneg_left (length_mul t x u y) (sq_nonneg (r * δ))).trans he
  exact (mul_lt_mul_of_pos_right hg hL).not_ge (hle.trans_eq (by unfold L; ring))

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
