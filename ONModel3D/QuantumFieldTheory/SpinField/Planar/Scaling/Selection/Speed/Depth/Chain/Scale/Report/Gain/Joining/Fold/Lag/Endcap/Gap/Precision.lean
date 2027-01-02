module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Stride
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the comparison accuracy before placing the annuli. A lower bound on the reciprocal stride follows from the volume bound, uniformly over every allowed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Real
open scoped Topology

variable {j k t : ℕ} {G A B H W ε θ : ℝ}

def demand (k : ℕ) (G A B : ℝ) := A+B+4+(k+1:ℝ)*G

theorem stride_price (hA : 0 ≤ A) (h₃ : 3 ≤ exp j)
    (ht : 1 ≤ t) (ht' : (t:ℝ) ≤ exp (G*j)) :
    exp (-demand k G A B*j) * (3*exp (B*j)) ≤ (t:ℝ)⁻¹^k * (t:ℝ)⁻¹ := by
  have hf := inv_anti₀ (Nat.cast_pos (α := ℝ) |>.mpr ht) ht'
  rw [← pow_succ]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hf (k+1))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_neg,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp,demand]
  push_cast
  linarith only [mul_nonneg hA (Nat.cast_nonneg (α := ℝ) j),Nat.cast_nonneg (α := ℝ) j]

theorem margin (hε : 0 < ε) (hu : ε ≤ 1) (H : ℝ) :
    ∀ᶠ j : ℕ in atTop, 800*(H+1) ≤ exp (ε*j) ∧ exp (ε*j) ≤ exp j := by
  have ht := (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε))
  filter_upwards [ht.eventually_ge_atTop (800*(H+1))] with j hj
  exact ⟨hj,exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hu)⟩

theorem cap (hH : 0 ≤ H) (hp : 800*(H+1) ≤ exp (ε*j)) (hq : exp (ε*j) ≤ exp j) (B : ℝ) :
    exp (ε*j)*(H*(3*exp (B*j))) ≤ exp ((B+2)*j) := by
  have hv : H*3 ≤ exp j := by linarith only [hH,hp,hq]
  rw [← mul_assoc H]
  exact (mul_le_mul hq (mul_le_mul_of_nonneg_right hv (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans_eq (by rw [← exp_add,← exp_add]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
