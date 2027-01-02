module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Bound the discarded arms and the uncut first term with a single geometric factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Finset PowerSeries WordJet Lag
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    (S : System Ω κ) (B R : ℝ) (O X : Ω → Direction) (n k : ℕ)
    {m : ℕ} {ρ A L : ℝ}

/-- Upper bounds for every retained order on one and the same system. -/
structure Estimate (ρ A : ℝ) : Prop where
  first : |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ A*ρ^n
  term : ∀ i < n, ∀ b q, q ≤ k → |coeff q (S.term B O i n b)| ≤ A*ρ^(n-i)
  column : ∀ i < n, ∀ b q, q ≤ k → |coeff q (S.column B R X i b)| ≤ A

def charge (κ : Type) [Fintype κ] (k : ℕ) (ρ : ℝ) :=
  1 + Fintype.card κ * (k+1 : ℝ) * (1-ρ)⁻¹

theorem tail (hm : m ≤ n) (hρ : 0 ≤ ρ) (hd : ρ < 1) (hA : 1 ≤ A)
    (h : Estimate S B R O X n k ρ A) :
    |coeff k (observed S B R O X n) - recent (arm S B O n) (value S B R X n) m k| ≤
      charge κ k ρ * A^2 * ρ^m := by
  have ha := zero_le_one.trans hA
  have ht (i) (hi : i < n-m) (b : κ) :
      |coeff k (S.term B O i n b * S.column B R X i b)| ≤
        ((k+1 : ℝ) * A^2 * ρ^m) * ρ^(n-m-i) + 0 := by
    have hi' : i < n := by omega
    refine (paired (mul_nonneg ha (pow_nonneg hρ _))
      (h.term i hi' b) (h.column i hi' b)).trans_eq ?_
    rw [show n-i = m+(n-m-i) by omega,pow_add]
    ring
  have hf : |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ A^2 * ρ^m :=
    h.first.trans (mul_le_mul (by nlinarith only [hA])
      (pow_le_pow_of_le_one hρ hd.le hm) (pow_nonneg hρ _) (sq_nonneg A))
  rw [identity S B R O X n k hm]
  refine (abs_add_le _ _).trans ((add_le_add hf (across hρ hd (by positivity) ht)).trans_eq ?_)
  unfold charge
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
