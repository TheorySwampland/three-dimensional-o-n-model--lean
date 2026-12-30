module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Link
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the cutoff radius to be the inverse cube root of the
number of points. The integrated cost per ordered tuple grows by
the power of a factorial given by the singularity over dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Function
open scoped ENNReal

private theorem pow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (t : ℝ) :
    (x^n)^t = (x^t)^n := by
  rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]

private theorem exponential (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ((n:ℝ)^t)^n ≤ (Real.exp 1 ^ t)^n * (n.factorial:ℝ)^t := by
  rw [← pow_comm (by positivity),← pow_comm (by positivity),Real.exp_one_pow,
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
      (Real.pow_div_factorial_le_exp n (by positivity) n)) ht

private theorem choose_radius {n : ℕ} (hn : 0 < n) {α P : ℝ} (hα : 0 ≤ α) (hP : 0 ≤ P) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (r^(-α) * (1 + n * (P*r^3)))^n ≤
        (Real.exp 1 ^ (α/3) * (1+P))^n * (n.factorial:ℝ)^(α/3) := by
  let r := (n:ℝ)^(-(1/3):ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : r^3 = (n:ℝ)⁻¹ := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity),show (-(1/3):ℝ) * (↑(3:ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hr : r^(-α) = (n:ℝ)^(α/3) := by
    unfold r
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  refine ⟨r,by unfold r; positivity,Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num),?_⟩
  rw [hr,h,mul_left_comm (n:ℝ),mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_one,
    mul_pow,mul_pow,mul_right_comm _ ((1+P)^n)]
  exact mul_le_mul_of_nonneg_right (exponential _ _ (by positivity)) (by positivity)

def rate (K α : ℝ) := Real.exp 1 ^ (α/3) * (1 + price K (2*α))

theorem rate_pos {K α : ℝ} (hK : 0 ≤ K) (hu : 2*α < 3) : 0 < rate K α :=
  mul_pos (by positivity) (add_pos_of_pos_of_nonneg one_pos (price_nonneg hK hu))

variable {I X : Type} [Fintype I] [LinearOrder I] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {δ : X → X → ℝ} {K α : ℝ}
    {d : (I → X) → I → ℝ}

theorem Cubic.factorial (h : Cubic μ δ K) (hm : Measurable (uncurry δ)) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hu : 2*α < 3) (hd : Linked δ d) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (d x i)^(-α)) ∂Measure.pi (fun _ => μ)) ≤
      ENNReal.ofReal (rate K α ^ Fintype.card I * ((Fintype.card I).factorial:ℝ)^(α/3)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hz|hp
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp hz
    simp
  obtain ⟨r,hr,hr',he⟩ := choose_radius hp hα (price_nonneg hK hu)
  exact (h.linked hm hK hα hu hr hr' hd).trans (ENNReal.ofReal_le_ofReal he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
