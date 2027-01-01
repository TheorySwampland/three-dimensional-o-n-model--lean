module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Leading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate a row and a difference of rows using the same law, transfer operators, and low readings at every cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset PowerSeries WordJet
open Relay (System)
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    (S : System Ω κ) (B R : ℝ) (O X : Ω → Direction) (n k : ℕ)
    {ρ F A L D Z η : ℝ}

def observed : Direction := C (Relay.volume B R n) * S.law.law (O * X)

omit [Fintype κ] in
theorem observed_sub (P : Ω → Direction) :
    observed S B R (O-P) X n = observed S B R O X n - observed S B R P X n := by
  have hs := map_sub (Relay.pairing S.law X) O P
  change S.law.law (X * (O-P)) = S.law.law (X * O) - S.law.law (X * P) at hs
  rw [observed,observed,observed,mul_comm (O-P),mul_comm O X,mul_comm P X,hs,mul_sub]

theorem sweep (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hf : |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ F)
    (hp : ∀ i < n, ∀ b h, 0 < h → h ≤ k →
      |coeff h (S.term B O i n b)| ≤ A * ρ^(n-i))
    (hz : ∀ i < n, ∀ b, |coeff 0 (S.term B O i n b)| ≤ Z * ρ^(n-i) + η)
    (hl : ∀ i < n, ∀ b h, h < k → |coeff h (S.column B R X i b)| ≤ L)
    (hd : ∀ i < n, ∀ b, |coeff k (S.column B R X i b)| ≤ D)
    (hZ : 0 ≤ Z) (hη : 0 ≤ η) (hD : 0 ≤ D) :
    |coeff k (observed S B R O X n)| ≤
      F + Fintype.card κ * k * (A * L) * (1-ρ)⁻¹ +
      Fintype.card κ * (Z * (1-ρ)⁻¹ + n * η) * D := by
  have ht (i) (hi : i < n) (b) :
      |coeff k (S.term B O i n b * S.column B R X i b)| ≤
        (k * (A * L) + Z * D) * ρ^(n-i) + η * D := by
    refine (leading (mul_nonneg hA (pow_nonneg hρ _))
      (add_nonneg (mul_nonneg hZ (pow_nonneg hρ _)) hη)
      (hp i hi b) (hz i hi b) (hl i hi b) (hd i hi b)).trans_eq ?_
    ring
  rw [observed,S.expansion,map_add,map_sum]
  simp_rw [map_sum]
  refine (abs_add_le _ _).trans ((add_le_add hf (across hρ hρ'
    (add_nonneg (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hA hL)) (mul_nonneg hZ hD)) ht)).trans_eq ?_)
  ring

theorem sweep_all (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hf : |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ F)
    (hp : ∀ i < n, ∀ b h, h ≤ k → |coeff h (S.term B O i n b)| ≤ A * ρ^(n-i))
    (hl : ∀ i < n, ∀ b h, h ≤ k → |coeff h (S.column B R X i b)| ≤ L) :
    |coeff k (observed S B R O X n)| ≤
      F + Fintype.card κ * (k+1 : ℝ) * (A * L) * (1-ρ)⁻¹ := by
  refine (sweep S B R O X n k hρ hρ' hA hL hf
    (fun i hi b h _ hh => hp i hi b h hh)
    (fun i hi b => le_trans (hp i hi b 0 (Nat.zero_le k)) (le_of_eq (add_zero _).symm))
    (fun i hi b h hh => hl i hi b h hh.le)
    (fun i hi b => hl i hi b k le_rfl) hA le_rfl hL).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
