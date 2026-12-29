module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Expansion
import Mathlib.Tactic.Linarith

/-! The heat cost of a reflected pair, with the exponents fixed before the dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix

open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open UniqueCFT.Entropy.SSA (Resolution)
open Optimize (D)
open Real

variable {I : Type} [Fintype I] [DecidableEq I]
    {r C ε s z : ℝ} {P Q : Matrix (D I) (D I) ℝ}

/-- Bounds before applying the common weight. Only one positive power
of the heat multipliers is requested. -/
def Modes (P : Matrix (D I) (D I) ℝ) (C r s ε : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (X : J → Matrix I I ℝ) (α : J → ℝ),
    P = reflected (factor X α) ∧ (∀ j, 0 ≤ α j) ∧
      (∀ j, nuclear (X j) ≤ exp (C*r)) ∧ (∑ j, α j ^ s) ≤ exp (ε*r)

theorem of_board {J : Type} [Fintype J] [DecidableEq J]
    {T : Matrix J J ℝ} {A : J → Matrix I I ℝ} {g m : ℕ} {ρ B : ℝ}
    (d : Resolution T) (hρ : 0 < ρ) (hz : 0 < z)
    (hd : ∀ i, d.val i ≤ ρ) (h : Board.Bound A B) (hs : 0 < s)
    (hm : (m:ℝ) ≤ g*s) (hb : ρ^g/z*B ≤ exp (C*r)^2)
    (ht : (T^m).trace/ρ^m ≤ exp (ε*r)) :
    Modes (z⁻¹ • Board.sew A (T^g)) C r s ε := by
  obtain ⟨X,α,he,ha,hx,hu⟩ := Board.expand d g hρ hz hd h
  exact ⟨J,_,X,α,he,fun j => (ha j).1,fun j =>
    le_of_sq_le_sq ((hx j).trans hb) (exp_pos _).le,(hu hs hm).trans ht⟩

theorem exponent (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ s > (0:ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] {r z : ℝ}
      {P Q : Matrix (D I) (D I) ℝ} {V : Matrix I I ℝ}, 0 ≤ r → 0 < z →
      Modes P C r s ε → ‖V‖ ≤ exp (C*r) → 1 / Real.sqrt z ≤ exp (C*r) →
      Q = z⁻¹ • ((V ⊗ₖ V) * P * (V ⊗ₖ V)) → 0 ≤ Q → Q.trace = 1 →
      Expansion Q (exp (2*ε*r)) := by
  obtain ⟨s,hs,h⟩ := estimate hε hC
  refine ⟨s,hs,?_⟩
  intro I _ _ r z P Q V hr hz hP hV hZ he hp ht
  obtain ⟨J,_,X,α,rfl,hα,hX,ha⟩ := hP
  have hq : Q = reflected (adjusted X α V z) :=
    he.trans (reflected_adjusted X α V z hz).symm
  refine ⟨J,_,adjusted X α V z,hq,?_⟩
  rw [hq] at hp ht
  refine (h hr α X V z hα hz hX hV hZ hp ht).trans ?_
  refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, two_mul,add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
