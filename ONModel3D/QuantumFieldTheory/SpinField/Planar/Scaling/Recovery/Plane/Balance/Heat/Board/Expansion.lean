module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact heat decomposition before tilting. Zero modes need
no inverse and simply receive zero coefficient for a positive gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix Finset
open UniqueCFT.Entropy.SSA (Resolution)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator
open Set

variable {I J : Type} [Fintype J] [DecidableEq J] {T : Matrix J J ℝ}
    {A : J → Matrix I I ℝ} {ρ z B : ℝ} {g : ℕ}

theorem reflected_eq (A : J → Matrix I I ℝ) (d : Resolution T) (g : ℕ)
    (hρ : 0 < ρ) (hz : 0 < z) :
    z⁻¹ • sew A (T^g) =
      reflected (factor (reading A d ρ z g) (coefficient d ρ g)) := by
  rw [sew_power A d g,Finset.smul_sum,reflected]
  refine Finset.sum_congr rfl fun k _ => ?_
  let a := coefficient d ρ g k
  let b := ρ^g/z
  have ha : 0 ≤ a := pow_nonneg (div_nonneg (d.nonneg k) hρ.le) _
  have hb : 0 ≤ b := by unfold b; positivity
  have he : z⁻¹ * d.val k ^ g = (Real.sqrt a*Real.sqrt b)*(Real.sqrt a*Real.sqrt b) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha,Real.mul_self_sqrt hb]
    dsimp only [a,b,coefficient]
    rw [div_pow]
    field_simp
  simp only [factor,reading,smul_smul,smul_kronecker,kronecker_smul]
  rw [he]

variable [Fintype I] [DecidableEq I]

theorem expand (d : Resolution T) (g : ℕ) (hρ : 0 < ρ) (hz : 0 < z)
    (hd : ∀ i, d.val i ≤ ρ) (h : Bound A B) :
    ∃ (X : J → Matrix I I ℝ) (α : J → ℝ),
      z⁻¹ • sew A (T^g) = reflected (factor X α) ∧
      (∀ i, α i ∈ Icc (0:ℝ) 1) ∧ (∀ i, nuclear (X i)^2 ≤ ρ^g/z*B) ∧
      ∀ {s : ℝ} {m : ℕ}, 0 < s → (m:ℝ) ≤ g*s →
        (∑ i, (α i)^s) ≤ (T^m).trace/ρ^m := by
  exact ⟨reading A d ρ z g,coefficient d ρ g,reflected_eq A d g hρ hz,limits d hρ hd g,
    h.nuclear_sq d hρ hz g,fun hs hm => power d hρ hd hs hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
