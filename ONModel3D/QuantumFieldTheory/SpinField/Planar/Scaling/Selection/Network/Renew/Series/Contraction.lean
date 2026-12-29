module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Chain
public import Mathlib.Analysis.Normed.Ring.Basic

/-! A left one-step contraction controls every marked chain. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew

theorem marked_flip {S : Type*} [Monoid S] (A R : S) (n : ℕ) :
    marked A R n = (A*R)^n * A := by
  induction n with
  | zero => simp [marked]
  | succ n ih =>
    calc
      marked A R n.succ = (A*R)*marked A R n := by
        simp only [marked,pow_succ',mul_assoc]
      _ = _ := by simp only [ih,pow_succ',mul_assoc]

/-- Only the norm of the composed step (A R) enters the exponent. -/
theorem marked_norm_le {S : Type*} [SeminormedRing S] (A R : S) {q : ℝ}
    (hA : ‖A‖ ≤ 1) (hAR : ‖A*R‖ ≤ q) (n : ℕ) :
    ‖marked A R n‖ ≤ q^n := by
  cases n with
  | zero => simpa [marked] using hA
  | succ n =>
    have hq : 0 ≤ q := (norm_nonneg _).trans hAR
    rw [marked_flip]
    calc
      _ ≤ ‖(A*R)^n.succ‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ q^n.succ * 1 := mul_le_mul
        ((norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hAR _))
        hA (norm_nonneg _) (pow_nonneg hq _)
      _ = _ := mul_one _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
end
