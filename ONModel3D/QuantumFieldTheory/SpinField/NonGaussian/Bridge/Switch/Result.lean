module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Pair
import Mathlib.Tactic.Abel

/-! The four-labelled-leg case of `large-charge/dipole.md` (3) for
arbitrary background charge. Applications include the same-sign triangle
of `large-charge/collisionlimit.md` (3), the complex four-point Wick
bound and the six-point step of `large-charge/chargecriterion.md` (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY Switch

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {J : E → ℝ}

/- Collect powers of the circle characters in the additive group of charges. -/
local macro "collect_charge" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

omit [Fintype I] in
private theorem exchange_product (p r a c : Charge I) :
    p * c / a * (r * a / c) = p * r := by collect_charge

omit [Fintype I] in
private theorem exchange_difference (p r a b c d : Charge I) (h : p / r = a*b / (c*d)) :
    p * c / a / (r * a / c) = b*c / (a*d) := by
  rw [div_eq_iff_eq_mul.mp h]
  collect_charge

/-- Keep the sum of the charges of the two copies fixed. In their
difference, pair the labelled positive leg at `a` with `c` or `d`. -/
theorem fourier_switch (hJ : ∀ e, 0 ≤ J e) (p r : Charge I) (a b c d : I)
    (h : p/r = evaluation a * evaluation b / (evaluation c * evaluation d)) :
    fourier g.charge J p * fourier g.charge J r ≤
      fourier g.charge J (p * evaluation c / evaluation a) *
        fourier g.charge J (r * evaluation a / evaluation c) +
      fourier g.charge J (p * evaluation d / evaluation a) *
        fourier g.charge J (r * evaluation a / evaluation d) := by
  refine (Mass.fourier_product g hJ p r).mono
    ((Mass.fourier_product g hJ _ _).add (Mass.fourier_product g hJ _ _)) hJ ?_
  intro l
  have h' : p/r = evaluation a * evaluation b / (evaluation d * evaluation c) := by
    rw [h,mul_comm (evaluation d)]
  rw [exchange_product,exchange_product,exchange_difference _ _ _ _ _ _ h,
    exchange_difference _ _ _ _ _ _ h',h,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (orient_nonneg l _)
  rw [mul_comm (evaluation a) (evaluation b)]
  exact orient_triangle l b a c d

/-- The complex Wick comparison with two positive and two negative labels. -/
theorem fourier_four_wick (hJ : ∀ e, 0 ≤ J e) (a b c d : I) :
    fourier g.charge J (evaluation a * evaluation b / (evaluation c * evaluation d)) ≤
      fourier g.charge J (evaluation a / evaluation c) *
        fourier g.charge J (evaluation b / evaluation d) +
      fourier g.charge J (evaluation a / evaluation d) *
        fourier g.charge J (evaluation b / evaluation c) := by
  let p := evaluation a * evaluation b / (evaluation c * evaluation d)
  have hs := fourier_switch g hJ p 1 a b c d (div_one _)
  have hc : p * evaluation c / evaluation a = evaluation b / evaluation d := by
    unfold p
    collect_charge
  have hd : p * evaluation d / evaluation a = evaluation b / evaluation c := by
    unfold p
    collect_charge
  rw [fourier_one,mul_one,hc,hd,one_mul,mul_comm,mul_comm
    (fourier _ _ (evaluation b / evaluation c))] at hs
  exact hs

theorem fourier_pair_triangle (hJ : ∀ e, 0 ≤ J e) (a b u x : I) :
    fourier g.charge J (evaluation a * evaluation b / evaluation x ^ 2) *
      fourier g.charge J (evaluation u / evaluation x) ≤
    fourier g.charge J (evaluation a * evaluation u / evaluation x ^ 2) *
      fourier g.charge J (evaluation b / evaluation x) +
    fourier g.charge J (evaluation b * evaluation u / evaluation x ^ 2) *
      fourier g.charge J (evaluation a / evaluation x) := by
  let p := evaluation a * evaluation b / evaluation x ^ 2
  let r := evaluation u / evaluation x
  have hs := fourier_switch g hJ p r b a u x (by unfold p r; collect_charge)
  have h₁ : p * evaluation u / evaluation b = evaluation a * evaluation u / evaluation x ^ 2 := by
    unfold p
    collect_charge
  have h₂ : r * evaluation b / evaluation u = evaluation b / evaluation x := by
    unfold r
    collect_charge
  have h₃ : p * evaluation x / evaluation b = evaluation a / evaluation x := by
    unfold p
    collect_charge
  have h₄ : r * evaluation b / evaluation x = evaluation b * evaluation u / evaluation x ^ 2 := by
    unfold r
    collect_charge
  rw [h₁,h₂,h₃,h₄,mul_comm (fourier _ _ (evaluation a / evaluation x))] at hs
  exact hs

/-- The three-site comparison includes all residual radii, even if
there are coincidences between the two ends and the time mark. -/
theorem pairResponse_triangle {q : I → ℝ} (hq : 0 ≤ q) (a b u x : I) :
    pairResponse g q a b x * response g q u x ≤
      pairResponse g q a u x * response g q b x +
      pairResponse g q b u x * response g q a x := by
  have h := mul_le_mul_of_nonneg_left (fourier_pair_triangle g (g.weaken_nonneg q) a b u x)
    (show 0 ≤ Real.sqrt (q a) * Real.sqrt (q b) * q x * (Real.sqrt (q u) * Real.sqrt (q x))
      from mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (hq x))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  simp only [pairResponse_eq,response]
  rw [mul_add] at h
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h (le_of_eq (by congr 1 <;> ac_rfl)))

/-- Exchange at fixed `i,j` before taking a nonnegative window sum.
The inverse of the first outgoing charge in the second term is used. -/
theorem fourier_six_le (hJ : ∀ e, 0 ≤ J e) (x y i j : I) :
    fourier g.charge J (evaluation x ^ 2 / evaluation y ^ 2) *
      fourier g.charge J (evaluation x / evaluation y * (evaluation i / evaluation j)) ≤
    fourier g.charge J (evaluation x / evaluation y) *
      fourier g.charge J (evaluation x ^ 2 / evaluation y ^ 2 * (evaluation i / evaluation j)) +
    fourier g.charge J (evaluation x ^ 2 / (evaluation y * evaluation j)) *
      fourier g.charge J (evaluation y ^ 2 / (evaluation x * evaluation i)) := by
  let p := evaluation x ^ 2 / evaluation y ^ 2
  let r := evaluation x / evaluation y * (evaluation i / evaluation j)
  have hs := fourier_switch g hJ p r x j y i (by unfold p r; collect_charge)
  have h₁ : p * evaluation y / evaluation x = evaluation x / evaluation y := by
    unfold p
    collect_charge
  have h₂ : r * evaluation x / evaluation y = p * (evaluation i / evaluation j) := by
    unfold p r
    collect_charge
  have h₃ : p * evaluation i / evaluation x =
      (evaluation y ^ 2 / (evaluation x * evaluation i))⁻¹ := by
    unfold p
    collect_charge
  have h₄ : r * evaluation x / evaluation i = evaluation x ^ 2 / (evaluation y * evaluation j) := by
    unfold r
    collect_charge
  rw [h₁,h₂,h₃,h₄,Current.fourier_inv,
    mul_comm (fourier _ _ (evaluation y ^ 2 / (evaluation x * evaluation i)))] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
