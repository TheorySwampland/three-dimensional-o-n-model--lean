module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single uniform comparison gives both the fixed half-unit tolerance at every level and the exponentially small discrepancy on the last row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Finset Network
open Real (exp)

variable {κ I Y : Type} [Fintype Y]
    {F : Flow.Frame κ} {p : Band.Field κ}
    {i j k n : ℕ} {A : I → Fin (n+1) → κ → Bool → ℕ → ℝ} {y : Y → I}

theorem compatible (hj : 1 ≤ j)
    (h : ∀ (q : Fin (n+1)) (z : κ) (o : ℕ), o ≤ k →
      Band.Matched (fun u t => A u q z t o) y
        (p j (Band.rung F i n q) z o) (p (j-1) (Band.rung F i n q) z o) (exp (-1*j))) :
    Relay.Record.Compatible A F p j i k y := by
  have he : exp (-1*j) ≤ 1/2 := by
    rw [neg_one_mul,Real.exp_neg,inv_eq_one_div]
    have hj' : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr hj
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith only [hj'] : (2:ℝ) ≤ (j:ℝ)+1).trans (Real.add_one_le_exp _))
  constructor
  · intro q z o ho
    obtain ⟨ht,hu⟩ := h q z o ho
    exact ⟨fun u => (ht u).trans he,hu.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩
  intro _ z
  simpa only [Band.last] using h (Fin.last n) z k le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
