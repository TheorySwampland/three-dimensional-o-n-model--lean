module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the full number of side integrals and their common word coefficient before choosing the depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Filter Network Real
open Meet (PositiveScale window)
open scoped Topology

variable {l : Filter ℕ} {w : ℕ → ℝ} {D L : ℝ}

theorem charge (hw : PositiveScale l w) (hD : 0 ≤ D) (hL : 1 ≤ L) (k M : ℕ) :
    ∃ N : ℕ, ∀ᶠ s in l, ∀ n : ℕ, (n:ℝ) ≤ L*window w s →
      let E := ((k:ℝ)+1)*w s^N
      E + exp (D*window w s)*(n*E) ≤ w s^M := by
  obtain ⟨N,hN⟩ := Lag.Puncture.Tile.rate hw (((k:ℝ)+1)*(1+L)) (D+1) M
  refine ⟨N,?_⟩
  filter_upwards [hw.large,hw.pos,hN] with s hs hp h n hn E
  let W := window w s
  have hW : 0 ≤ W := zero_le_one.trans hs
  have h₀ : W ≤ exp W :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h₁ : 1 ≤ exp (D*W)*exp W := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr (mul_nonneg hD hW)) (hs.trans h₀)
  have h₂ : (n:ℝ) ≤ L*exp W :=
    hn.trans (mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hL))
  have he : 1+exp (D*W)*n ≤ (1+L)*exp ((D+1)*W) := by
    rw [add_mul D,one_mul,Real.exp_add,add_mul,one_mul,mul_left_comm L]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
  calc
    _ = (1+exp (D*W)*n)*E := by ring
    _ ≤ (1+L)*exp ((D+1)*W)*E :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (by positivity) (pow_pos hp _).le)
    _ = ((k:ℝ)+1)*(1+L)*exp ((D+1)*W)*w s^N := by unfold E; ring
    _ ≤ w s^M := h.trans (half_le_self (pow_pos hp _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
