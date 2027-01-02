module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Precision
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the fixed costs into the exponential reserve without changing the power of the spatial separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Real
open scoped Topology

variable {j k t : ℕ} {G A B H W ε θ : ℝ}

theorem error (hG : 0 ≤ G) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hp : 800*(H+1) ≤ exp (ε*j)) (hq : exp (ε*j) ≤ exp j) (k : ℕ) (A : ℝ) :
    let η := exp (-demand k G A B*j)
    let K := exp (B*j)
    exp (ε*j)*(η+η*K + η*(H*(3*K))) ≤ exp (-A*j) := by
  intro η K
  have hη : 0 ≤ η := (exp_pos _).le
  have hK : 1 ≤ K := one_le_exp_iff.mpr (mul_nonneg hB (Nat.cast_nonneg _))
  have hf : 2+H*3 ≤ exp j := by linarith only [hH,hp,hq]
  have hx : η+η*K + η*(H*(3*K)) ≤ exp j*(η*K) := by
    have hh := mul_le_mul_of_nonneg_right hf (mul_nonneg hη (zero_le_one.trans hK))
    linarith only [hh,le_mul_of_one_le_right hη hK]
  refine (mul_le_mul hq hx (by positivity) (exp_pos _).le).trans ?_
  unfold η K
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp,demand]
  linarith only [Nat.cast_nonneg (α := ℝ) j,
    mul_nonneg (mul_nonneg (show 0 ≤ (k+1:ℝ) by positivity) hG) (Nat.cast_nonneg (α := ℝ) j)]

theorem mass (hH : 0 ≤ H) (hW : 1 ≤ W) (hp : 800*(H+1) ≤ exp (ε*j))
    {g : ℝ} (hg : 0 ≤ g) (ht : θ ≤ 200*g) :
    exp (ε*j)*(H*(θ*(3*W)+θ)) ≤ exp (2*ε*j)*W*g := by
  have h₀ := zero_le_one.trans hW
  have he : θ*(3*W)+θ ≤ 800*W*g := by
    linarith only [ht,mul_le_mul_of_nonneg_right ht h₀,le_mul_of_one_le_left hg hW]
  have hc : H*800 ≤ exp (ε*j) := by linarith only [hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hH) (exp_pos _).le).trans ?_
  rw [show H*(800*W*g) = H*800*(W*g) by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (mul_nonneg h₀ hg))
    (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,← exp_add,show ε*j+ε*j = 2*ε*j by ring,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
