module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! The two-copy lower bound and complex Wick comparison on a
remaining graph. The two negative labels can be averaged independently
with their full remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)

/-- Each label carries one factor of the square root of the remaining
time. No disjointness is assumed between the four sites. -/
theorem two_copy (q : I → ℝ) (a b x y : I) :
    (response G q a x * response G q b y)^2 ≤
      four G a b x y q * (response G q a x * response G q b y +
        response G q a b * response G q x y) := by
  have h := fourier_pair_le G.charge (G.weaken_nonneg q)
    (evaluation a / evaluation x) (evaluation b / evaluation y)
  rw [div_mul_div_comm,div_eq_mul_inv _ (evaluation a / evaluation x),inv_div,
    div_mul_div_comm] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left
    (fourier_four_wick G (G.weaken_nonneg q) b x y a)
    (fourier_nonneg _ (G.weaken_nonneg q) _))
  have hv := mul_le_mul_of_nonneg_left hu
    (sq_nonneg (Real.sqrt (q a) * Real.sqrt (q b) * Real.sqrt (q x) * Real.sqrt (q y)))
  rw [response_comm G q a x, response_comm G q a b]
  simp only [four,Sector.residual_eq,Sector.ratePower_add,Current.ratePower_single,
    Function.comp_apply,Current.monomial_mul,Current.monomial_single,pow_one,
    response,mul_comm (evaluation b) (evaluation a)]
  rw [← Current.fourier_inv _ _ (evaluation x / evaluation a),inv_div]
  rw [← Current.fourier_inv _ _ (evaluation x / evaluation a),inv_div] at hv
  exact le_trans (le_of_eq (by ring)) (le_trans hv (le_of_eq (by ring)))

/-- Product of the two rows averaged separately on a probability window. -/
def product (q : I → ℝ) (a b : I) (S : Finset α) (F : α → I) : ℝ :=
  ((S.card : ℝ)^2)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, response G q a (F x) * response G q b (F y)

/-- The two-point function averaged over two labels of the same window. -/
def window (q : I → ℝ) (S : Finset α) (F : α → I) : ℝ :=
  ((S.card : ℝ)^2)⁻¹ * ∑ x ∈ S, ∑ y ∈ S, response G q (F x) (F y)

omit [DecidableEq I] in
theorem product_eq (q : I → ℝ) (a b : I) (S : Finset α) (F : α → I) :
    product G q a b S F =
      ((∑ x ∈ S, response G q a (F x)) / S.card) *
        ((∑ y ∈ S, response G q b (F y)) / S.card) := by
  rw [div_mul_div_comm,← sq,Finset.sum_mul_sum,div_eq_mul_inv,mul_comm]
  rfl

theorem product_sq (q : I → ℝ) (a b : I) (S : Finset α) (F : α → I) :
    product G q a b S F ^ 2 ≤ average G S F a b q *
      (product G q a b S F + response G q a b * window G q S F) := by
  let r (x y : α) := response G q a (F x) * response G q b (F y)
  let f (x y : α) := four G a b (F x) (F y) q
  let u (x y : α) := r x y + response G q a b * response G q (F x) (F y)
  have hf (x y) : 0 ≤ f x y := four_nonneg _ _ _ _ _ _
  have hu (x y) : 0 ≤ u x y :=
    add_nonneg (mul_nonneg (response_nonneg ..) (response_nonneg ..))
      (mul_nonneg (response_nonneg ..) (response_nonneg ..))
  have ht : (∑ x ∈ S, ∑ y ∈ S, r x y)^2 ≤
      (∑ x ∈ S, ∑ y ∈ S, f x y) * (∑ x ∈ S, ∑ y ∈ S, u x y) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun x _ => Finset.sum_nonneg fun y _ => hf x y)
      (fun x _ => Finset.sum_nonneg fun y _ => hu x y) fun x _ =>
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun y _ => hf x y) (fun y _ => hu x y)
          fun y _ => two_copy G q a b (F x) (F y)
  simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  unfold product average window
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by unfold r f; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
