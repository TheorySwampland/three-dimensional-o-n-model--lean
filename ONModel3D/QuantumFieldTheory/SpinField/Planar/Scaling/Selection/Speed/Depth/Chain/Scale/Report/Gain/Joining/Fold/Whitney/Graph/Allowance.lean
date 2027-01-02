module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the matrix estimate with the shrinking test radius. The final comparison on the graph window absorbs a fixed exponential in diagram size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet
open Meet (PositiveScale window depth lower_depth)
open Cut.Wall (feeAt)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {w : ℕ → ℝ} {l : Filter ℕ}
    {L j k : ℕ} {H K M α σ V : ℝ} {p : Read.Budget k}

def exponent (α : ℝ) (k : ℕ) := α/((k:ℝ)+1)/2

theorem exponent_pos (hα : 0 < α) (k : ℕ) : 0 < exponent α k := by
  unfold exponent; positivity

theorem fits (κ : Type) [Fintype κ] (L : ℕ) (H K M : ℝ) (hα : 0 < α) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Read.Budget k, p.radius = Arm.test α k j →
      Fits p κ L H K (M*exp (exponent α k*j)) := by
  filter_upwards [Contact.close_room (exponent_pos hα k) (M*feeAt κ L H K)] with j hj p he
  refine ⟨(exp_pos _).le.trans_eq he.symm,he.trans_le (TreeJet.test_le hα k j),?_⟩
  rw [he,Arm.test]
  refine le_trans (le_of_eq ?_) hj
  rw [show exp (-(α/((k:ℝ)+1))*j)*(M*exp (exponent α k*j))*feeAt κ L H K =
      exp (-(α/((k:ℝ)+1))*j)*exp (exponent α k*j)*(M*feeAt κ L H K) by ring,
    ← exp_add,show -(α/((k:ℝ)+1))*j + exponent α k*j = -exponent α k*j by unfold exponent; ring]

theorem allowance (hw : PositiveScale l w) (hσ : 0 < σ) (hV : 0 ≤ V) (B M : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, ∀ u ≤ B*window w s,
      3*exp (-σ*depth w D s)*exp (V*u) ≤ w s^M := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hσ).eventually_ge_atTop
    (2+V*B+M)] with D hD
  filter_upwards [hw.large,hw.pos] with s hs hp u hu
  have h₁ := mul_le_mul_of_nonneg_left (lower_depth w D s) hσ.le
  have h₂ := mul_le_mul_of_nonneg_right (show 2+V*B+M ≤ σ*D from hD) (zero_le_one.trans hs)
  have h₃ := mul_le_mul_of_nonneg_left hu hV
  have h₄ : (3:ℝ) ≤ exp 2 := by linarith only [add_one_le_exp 2]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans ?_
  rw [← exp_add,← exp_add,show w s^M = exp (M*log (w s)) by rw [exp_natCast_mul,exp_log hp],
    exp_le_exp]
  have hh : log (w s) = 1 - window w s := by unfold window; ring
  rw [hh]
  linarith only [hs,h₁,h₂,h₃,Nat.cast_nonneg (α := ℝ) M]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
