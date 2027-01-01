module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At fixed angular width the operator norm budget grows polynomially with the inverse error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Blend (loss loss_pos Polynomial Affine Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C A ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Fan

variable {s σ : ℝ}

def power := capCost+2

theorem power_one : 1 ≤ power := by unfold power; linarith only [capCost_pos]

def slope (s σ : ℝ) :=
  let d := π*(5*mass σ+2*power)
  d+(d+power)*(1/(s/4/π))

theorem slope_pos (hs : 0 < s) (hσ : 0 < σ) : 0 < slope s σ := by
  have := mass_pos hσ
  have := zero_lt_one.trans_le power_one
  unfold slope
  dsimp only
  positivity

theorem budget_le (hs : 0 < s) (hσ : 0 < σ) (hk : 1 ≤ k) :
    budget s (Fan.height σ (exp (power*k))) (exp (power*k)) ≤ exp (slope s σ*k) := by
  let l := Fan.height σ (exp (power*k))
  let d := π*(5*mass σ+2*power)
  have h₁ : π*l ≤ d*k := by
    unfold l d Fan.height
    rw [log_exp,mul_assoc π]
    apply mul_le_mul_of_nonneg_left _ pi_pos.le
    linarith only [le_mul_of_one_le_right (mass_pos hσ).le hk]
  have hb : exp (π*l)/(1/exp (power*k)) = exp (π*l+power*k) := by
    rw [exp_add,one_div,div_inv_eq_mul]
  change budget s l _ ≤ _
  rw [budget,hb,← exp_mul,← exp_add,exp_le_exp]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_right
    (add_le_add h₁ (le_refl (power*k))) (by positivity : 0 ≤ 1/(s/4/π)))).trans_eq
      (by unfold slope d; ring)

theorem accuracy (hk : 1 ≤ k) :
    (capCost+1)/exp (power*k) ≤ exp (-k) := by
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  unfold power
  linarith only [hk,le_mul_of_one_le_right capCost_pos.le hk]

theorem normalize (hA : 0 < A) (hk : 1 ≤ k) (hx : ‖x‖ = 1)
    (hY : Y ∈ M.commutant) (hn : ‖Y‖ ≤ exp (A*k)) (he : ‖x-Y Ω‖ ≤ exp (-k)) :
    ∃ Z, Fit M Ω x (A+1) k Z := by
  have hh : 1/2 ≤ ‖Y Ω‖ := by
    linarith only [hx,norm_le_norm_sub_add x (Y Ω),he,Refined.Transfer.neg_bound hk]
  have hp : 0 < ‖Y Ω‖ := by linarith only [hh]
  let z := (‖Y Ω‖:ℂ)⁻¹
  refine ⟨z • Y,M.commutant.toStarSubalgebra.smul_mem hY _,?_,
    norm_direction (norm_pos_iff.mp hp),?_⟩
  · have hz : ‖z‖ ≤ exp k := by
      rw [show z = (‖Y Ω‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg hp.le,← one_div]
      refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hh).trans ?_
      linarith only [hk,add_one_le_exp k]
    rw [norm_smul]
    refine (mul_le_mul hz hn (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hk,mul_nonneg hA.le (zero_le_one.trans hk)]
  exact (Strong.Hinge.direction_error hx (norm_pos_iff.mp hp)).trans
    (mul_le_mul_of_nonneg_left he zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
