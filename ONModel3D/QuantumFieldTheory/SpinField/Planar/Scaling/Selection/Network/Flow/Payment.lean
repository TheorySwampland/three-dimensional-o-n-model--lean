module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Even at the largest width, the weights of marked chains cover the
compensations used by the response equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

variable {B C ε r R M m : ℝ} {n L : ℕ} {w : Family}

/-- A bound independent of the number of marked spheres. -/
def ceiling (C ε : ℝ) (L : ℕ) : ℝ :=
  (max 1 C)^L * Real.exp (overhead L ε)

theorem ceiling_pos (C ε : ℝ) (L : ℕ) : 0 < ceiling C ε L :=
  mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) L) (Real.exp_pos _)

private theorem factor (hB : 1 ≤ B) (h : 4 * Real.exp 1 ≤ B) (n : ℕ) :
    (4 * B^3)^n * ((B⁻¹)^(10*n) * Real.exp (n * (1 + 5*Real.log B))) ≤ 1 := by
  have hB₀ := zero_lt_one.trans_le hB
  have h₁ : Real.exp (5*Real.log B) = B^5 := by
    rw [show (5:ℝ) = ((5:ℕ) : ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log hB₀]
  have h₂ : 4 * Real.exp 1 ≤ B^2 := h.trans (le_self_pow₀ hB (by decide))
  rw [Real.exp_natCast_mul,Real.exp_add,h₁,pow_mul,← mul_pow,← mul_pow]
  refine pow_le_one₀ (by positivity) ?_
  rw [inv_pow]
  field_simp
  nlinarith only [h₂]

theorem Span.pay (hB : 1 ≤ B) (h : 4 * Real.exp 1 ≤ B) (hC : 0 < C)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hr : 0 < r) (hw : Span B ε r (4 * (r * B^n)) w)
    (hl : w.1 ≤ L) (hm : count w.2 = n) (hM : 0 ≤ M) (hx : |m| ≤ M * (4 * B^3)^n) :
    |m| * load B C 1 w ≤ M * ceiling C ε L := by
  have hB₀ := zero_lt_one.trans_le hB
  have hc : C^w.1 ≤ (max 1 C)^L :=
    (pow_le_pow_left₀ hC.le (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hl)
  have he := Real.exp_le_exp.mpr (hw.expense_le hB hε hε₁ hr hl hm)
  rw [Real.exp_add] at he
  rw [load,hm,one_mul]
  calc
    _ ≤ (M * (4 * B^3)^n) * (((max 1 C)^L * (B⁻¹)^(10*n)) *
          (Real.exp (overhead L ε) * Real.exp (n * (1 + 5*Real.log B)))) :=
      mul_le_mul hx (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) he
        (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
    _ = (M * ceiling C ε L) *
          ((4 * B^3)^n * ((B⁻¹)^(10*n) * Real.exp (n * (1 + 5*Real.log B)))) := by
      unfold ceiling
      ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hM (ceiling_pos _ _ _).le) (factor hB h n)

namespace Weight

variable {P : Type*} [MeasurableSpace P] {a c : Weight P} {u : P → ℝ} {p : P} {K : ℝ}

theorem trim_eq (h : Pays a c u K p) : trim a c u K p = u p := by
  rw [trim,ite_eq_left h]

/-- The full weight of the source diagram suffices whenever the target
has nonnegative size. -/
theorem trim_diagram (hB : 0 < B) (hC : 0 < C) {σ : P → Family} (hσ : Measurable σ)
    (hc : 0 ≤ c.size p) (h : |u p| * load B C 1 (σ p) ≤ K * c.amp p) :
    trim ((diagram B C hB hC).pull σ hσ) c u K p = u p := by
  apply trim_eq
  change |u p| * (C^(σ p).1 * (B⁻¹)^(10*count (σ p).2)) *
    Real.exp (max 0 (expense B (σ p).2 - c.size p)) ≤ _
  rw [load,one_mul,← mul_assoc] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h
  exact max_le (zero_le_one.trans (expense_nonneg _ _)) (sub_le_self _ hc)

theorem trim_one (hB : 0 < B) (hC : 0 < C) {σ : P → Family} (hσ : Measurable σ)
    (h : |u p| * load B C 1 (σ p) ≤ K) :
    trim ((diagram B C hB hC).pull σ hσ) one u K p = u p :=
  trim_diagram hB hC hσ le_rfl (h.trans_eq (mul_one K).symm)

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
