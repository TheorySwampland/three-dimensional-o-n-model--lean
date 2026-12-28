module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Exchange
import Mathlib.Tactic.Abel

/-! Two backgrounds at an intact mark. In the second calculation
the direction is reversed, so reciprocal visit weights can be used
on the side carrying the known lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {y v i a b : I}

local macro "balance" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one, ofMul_inv]
             abel))

def source (y v i : I) := evaluation y * evaluation v / (evaluation i * evaluation i)

theorem source_pos (hi : q i = 1) (hv : q v = 1)
    (h : 0 < four G y v i i q) :
    0 < fourier G.charge (G.weaken q) (source y v i) := by
  rw [Jump.four_formula, hi, hv, Real.sqrt_one, mul_one, mul_one, mul_one] at h
  exact pos_of_mul_pos_right h (Real.sqrt_nonneg _)

theorem source_shift (hi : q i = 1) (hv : q v = 1)
    (h : 0 < four G y v i i q) (a b : I) :
    four G y v i i q * kernel G q (source y v i) a b =
      Real.sqrt (q y) * fourier G.charge (G.weaken q)
        (source y v i * evaluation a / evaluation b) := by
  have hp := source_pos hi hv h
  unfold source at hp ⊢
  rw [Jump.four_formula, hi, hv, Real.sqrt_one, mul_one, mul_one, mul_one,
    kernel, Switch.background, mul_assoc, mul_comm (fourier ..), div_mul_cancel₀ _ hp.ne']

theorem source_six (hi : q i = 1) (hv : q v = 1)
    (h : 0 < four G y v i i q) (ha : q a = 1) (hb : q b = 1) :
    four G y v i i q * kernel G q (source y v i) a b = six G q y v i b a := by
  rw [source_shift hi hv h]
  have he : source y v i * evaluation a / evaluation b =
      evaluation v * evaluation y * evaluation a / (evaluation i * evaluation i * evaluation b) := by
    unfold source
    balance
  simp only [he, six, Sector.residual_eq, Sector.ratePower_add, Current.ratePower_single,
    Function.comp_apply, Current.monomial_mul, Current.monomial_single, pow_one,
    hi, hv, ha, hb, Real.sqrt_one, one_mul, mul_one]

theorem source_end (hi : q i = 1) (hv : q v = 1)
    (h : 0 < four G y v i i q) (ha : q a = 1) :
    four G y v i i q * kernel G q (source y v i) a v = four G y a i i q := by
  have he : source y v i * evaluation a / evaluation v = source y a i := by
    unfold source
    balance
  rw [source_shift hi hv h, he, Jump.four_formula, hi, ha, Real.sqrt_one,
    mul_one, mul_one, mul_one]
  rfl

omit [DecidableEq I] in
theorem reverse_pos (hi : q i = 1) (h : 0 < response G q y i) :
    0 < fourier G.charge (G.weaken q) (evaluation i / evaluation y) := by
  rw [response_comm, response, hi, Real.sqrt_one, one_mul] at h
  exact pos_of_mul_pos_right h (Real.sqrt_nonneg _)

theorem reverse_end (hi : q i = 1) (h : 0 < response G q y i) (ha : q a = 1)
    (x : I) :
    Real.sqrt (q x) * response G q y i * kernel G q (evaluation i / evaluation y) a x =
      four G x y i a q := by
  have hp := reverse_pos hi h
  have he : evaluation i / evaluation y * evaluation a / evaluation x =
      (evaluation x * evaluation y / (evaluation i * evaluation a))⁻¹ := by balance
  rw [response_comm, response, hi, Real.sqrt_one, one_mul, kernel, Switch.background,
    he, Current.fourier_inv, ← mul_assoc, mul_assoc _ (fourier ..), mul_comm (fourier ..),
    div_mul_cancel₀ _ hp.ne', Jump.four_formula, hi, ha, Real.sqrt_one, mul_one, mul_one]

theorem reverse_four (hi : q i = 1) (h : 0 < response G q y i)
    (ha : q a = 1) (hb : q b = 1) :
    response G q y i * kernel G q (evaluation i / evaluation y) a b = four G b y i a q := by
  simpa only [hb, Real.sqrt_one, one_mul] using reverse_end hi h ha b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
