module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal

/-! Convert both terminal bounds and the measured column prices into a single geometric majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Finset PowerSeries WordJet Lag
open Real (exp)

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ}
    {B R ρ A D H Z : ℝ} {O X : Ω → Direction} {n k : ℕ}

theorem estimate (hρ : 0 ≤ ρ)
    (h : Lag.Terminal S B R O X n k ρ (D*ρ^n) H Z 0)
    (hd : D ≤ A) (hh : H ≤ A) (hz : Z ≤ A)
    (hc : ∀ i < n, ∀ b q, q ≤ k → |coeff q (S.column B R X i b)| ≤ A) :
    Estimate S B R O X n k ρ A := by
  refine ⟨h.start.trans (mul_le_mul_of_nonneg_right hd (pow_nonneg hρ _)),?_,hc⟩
  intro i hi b q hq
  rcases Nat.eq_zero_or_pos q with rfl|hp
  · have hv := h.constant i hi b
    rw [add_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hz (pow_nonneg hρ _))
  exact (h.positive i hi b q hp hq).trans (mul_le_mul_of_nonneg_right hh (pow_nonneg hρ _))

theorem scalar_le {σ : ℝ} {j : ℕ} (hσ : 0 < σ) (hA : 0 ≤ A) (hz : exp (σ*j)*Z ≤ A) :
    Z ≤ A := by
  rcases le_total Z 0 with h|h
  · exact h.trans hA
  exact (le_mul_of_one_le_left h (Real.one_le_exp_iff.mpr
    (mul_nonneg hσ.le (Nat.cast_nonneg _)))).trans hz

theorem restored {x y : ℝ} (h : |x-y| ≤ D) (hy : |y| ≤ H) (ha : D+H ≤ A) : |x| ≤ A := by
  simpa only [sub_add_cancel] using
    (abs_add_le (x-y) y).trans ((add_le_add h hy).trans ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
