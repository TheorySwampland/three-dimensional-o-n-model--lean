module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Reweight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Quantitative comparison on each marginal after common processing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open scoped Classical

variable {a : ℝ} {R : ℕ}

private theorem square_loss (ha : 0 < a) (hu : a ≤ 1/16) : (2 * √a) ^ 4 ≤ a := by
  rw [mul_pow, show (√a)^4 = a^2 by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt ha.le]]
  linarith only [mul_le_mul_of_nonneg_right hu ha.le]

private theorem normalized (ha : 0 < a) (x : ℝ) :
    |x| / (√a / 2) = |x/a| * (2 * √a) := by
  have hs := Real.sqrt_pos.mpr ha
  rw [abs_div, abs_of_pos ha, div_mul_eq_mul_div, div_eq_div_iff
    (by positivity) ha.ne']
  linarith only [congrArg (fun y : ℝ => |x| * y) (Real.sq_sqrt ha.le)]

/-- Recover a common good set on a marginal, after comparison of
the unconditioned densities in variation. Only an original-law moment
of the positive-degree part divided by the displacement scale is used. -/
theorem pointwise (P : Pair) (Z : P.Ω → ℝ) (ha : 0 < a) (hu : a ≤ 1/16) (R : ℕ)
    (he : variation P.atoms P.p (fun x => P.q x * Z x) ≤ a^(2*R+3))
    (hm : ∑ x ∈ P.atoms, P.q x * |(Z x - 1)/a| ^ (4*(2*R+4)) ≤ a⁻¹) :
    ∃ g ⊆ P.atoms, (∑ x ∈ P.atoms \ g, (P.p x + P.q x) ≤ a ^ R) ∧
      ∀ x ∈ g, 0 < P.q x ∧ |P.p x / P.q x - Z x| ≤ a ^ R ∧
        |P.p x / P.q x - 1| ≤ √a := by
  let d := 4*(2*R+4)
  have ha' : a ≤ 1 := by linarith only [hu]
  have hb : (2 * √a) ^ d ≤ a^(2*R+4) := by
    unfold d
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (square_loss ha hu) _

  have hc : (∑ x ∈ P.atoms, P.q x * |Z x - 1| ^ d) / (√a/2) ^ d ≤ a ^ (2*R+3) := by
    calc
      _ = (∑ x ∈ P.atoms, P.q x * |(Z x - 1)/a| ^ d) * (2*√a)^d := by
        rw [div_eq_mul_inv, sum_mul, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, normalized ha, mul_pow, mul_assoc]
      _ ≤ a⁻¹ * a ^ (2*R+4) := mul_le_mul hm hb (by positivity) (by positivity)
      _ = _ := by rw [pow_succ' a (2*R+3), inv_mul_cancel_left₀ ha.ne']
  have he' := (add_le_add he hc).trans (show a^(2*R+3) + a^(2*R+3) ≤ a^(R+1) * a^(R+1) by
    rw [← pow_add, show 2*R+3 = (R+1+(R+1))+1 by omega, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le (R+1+(R+1))),
      pow_nonneg ha.le (R+1+(R+1))])
  have hs : √a ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  obtain ⟨g, hg, hb', hh⟩ := reweight P Z (show 0 < d by unfold d; omega)
    (pow_pos ha _) (pow_le_one₀ ha.le ha') (by positivity : 0 < √a/2)
    (by linarith only [hs]) he'
  refine ⟨g, hg, hb'.trans ?_, ?_⟩
  · rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg ha.le R), pow_nonneg ha.le R]
  intro x hx
  obtain ⟨hp, h₁, h₂⟩ := hh x hx
  refine ⟨hp, h₁.trans (pow_le_pow_of_le_one ha.le ha' (Nat.le_succ _)), h₂.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg a)
  rw [← sq, Real.sq_sqrt ha.le] at ht
  have hpw : a ^ (R+1) ≤ a := pow_le_of_le_one ha.le ha' (Nat.succ_ne_zero R)
  linarith only [ht, hpw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
