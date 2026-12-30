module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Estimate products of inverse link distances in a common sampling
law. The nearest neighbor is allowed and so is any other choice of
one link from each point, possibly cut off at distance one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Finset Function
open scoped ENNReal

variable {I X : Type} [Fintype I] [LinearOrder I] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q : X → X → ℝ} {B : ℝ≥0∞}
    {δ : X → X → ℝ} {K α r : ℝ} {d : (I → X) → I → ℝ}

def Linked (δ : X → X → ℝ) (d : (I → X) → I → ℝ) : Prop :=
  ∀ x i, 0 ≤ d x i ∧ (1 ≤ d x i ∨ ∃ j, j ≠ i ∧ d x i = δ (x i) (x j))

omit [MeasurableSpace X] [Fintype I] [LinearOrder I] in
theorem Linked.charge (h : Linked δ d) (hα : 0 ≤ α) (hr : 0 < r) (hr' : r ≤ 1)
    (x : I → X) (i : I) :
    ((r / d x i)^α)^2 ≤ 1 ∨
      ∃ j, j ≠ i ∧ ((r / d x i)^α)^2 ≤ contact δ (2*α) r (x i) (x j) := by
  obtain ⟨hd,hj⟩ := h x i
  have he : ((r/d x i)^α)^2 = (r/d x i)^(2*α) := by
    rw [← Real.rpow_mul_natCast (div_nonneg hr.le hd),Nat.cast_ofNat,mul_comm]
  rw [he]
  by_cases hp : r/d x i ≤ 1
  · exact Or.inl (Real.rpow_le_one (div_nonneg hr.le hd) hp (by positivity))
  have hd' : 0 < d x i := hd.lt_of_ne fun h₀ => hp (by rw [← h₀,div_zero]; exact zero_le_one)
  have hs : d x i < r := (one_lt_div hd').mp (not_le.mp hp)
  obtain h1|⟨j,hji,hj⟩ := hj
  · exact ((hs.trans_le hr').not_ge h1).elim
  refine Or.inr ⟨j,hji,?_⟩
  rw [contact,← hj,ite_eq_left (show 0 < d x i ∧ d x i ≤ r from ⟨hd',hs.le⟩)]

theorem Cubic.scaled (h : Cubic μ δ K) (hm : Measurable (uncurry δ)) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hu : 2*α < 3) (hr : 0 < r) (hr' : r ≤ 1) (hd : Linked δ d) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (r / d x i)^α) ∂Measure.pi (fun _ => μ)) ≤
      (1 + Fintype.card I * ENNReal.ofReal (price K (2*α) * r^3))^Fintype.card I :=
  product_bound (contact_nonneg hr _) (measurable_contact hm (by positivity) r)
    (h.integral hm hK (by positivity) hu hr) _ (hd.charge hα hr hr')

theorem Cubic.linked (h : Cubic μ δ K) (hm : Measurable (uncurry δ)) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hu : 2*α < 3) (hr : 0 < r) (hr' : r ≤ 1) (hd : Linked δ d) :
    (∫⁻ x, ENNReal.ofReal (∏ i, (d x i)^(-α)) ∂Measure.pi (fun _ => μ)) ≤
      ENNReal.ofReal ((r^(-α) * (1 + Fintype.card I * (price K (2*α) * r^3)))^Fintype.card I) := by
  have hP := price_nonneg hK hu
  have he (x) : ENNReal.ofReal (∏ i, (d x i)^(-α)) =
      ENNReal.ofReal ((r^(-α))^Fintype.card I) * ENNReal.ofReal (∏ i, (r / d x i)^α) := by
    rw [← ENNReal.ofReal_mul (by positivity),← card_univ,← prod_const,← prod_mul_distrib]
    apply congrArg ENNReal.ofReal
    refine prod_congr rfl fun i _ => ?_
    rw [Real.div_rpow hr.le (hd x i).1,Real.rpow_neg hr.le,Real.rpow_neg (hd x i).1,
      div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_pow,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card I : ℝ)),ENNReal.ofReal_natCast]
  exact mul_le_mul_right (h.scaled hm hK hα hu hr hr' hd) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
