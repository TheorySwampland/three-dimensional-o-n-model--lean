module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Result
import Mathlib.Tactic.Linarith

/-! Use the same Gaussian decay for the central comparison and for the full range of admissible operator norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

variable {D E L : ℝ}

theorem scale (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hF : Fast.Test M Ω F P m) (hP : 0 ≤ P) (hA : 1 ≤ A) (hL : 0 ≤ L)
    (hk : 4 ≤ L^2) (hm : 2*(m:ℝ) ≤ L^2) (hc : P ≤ exp (D*L+E))
    (hz : ⟪Ω,z⟫_ℂ = 0) (hp : Prepared M.commutant Ω z A) :
    ∃ x ∈ (standard u v).toClosedSubmodule, ‖x‖ ≤ budget A D E m L ∧
      (∀ Y ∈ M.commutant, star Y = Y → ‖Y‖ ≤ exp (L^2/4) →
        ‖⟪Y Ω,x⟫_ℂ - (response F Ω (Y Ω) : ℂ)‖ ≤ budget A D E m L * exp (-(3/4)*L^2)) ∧
      ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω z‖ ≤ budget A D E m L * exp (-(3/4)*L^2) := by
  obtain ⟨x,hx,hn,hy,he⟩ := result u v hΩ hF hP hA hk hm hz hp
  have hb := fee_bound hA hP hL hc m
  have hh := mul_le_mul_of_nonneg_right hb (exp_pos (-(L^2))).le
  have hd := budget_nonneg A D E m L
  refine ⟨x,hx,hn.trans hb,fun Y hY hs h₁ => ?_,he.trans (hh.trans ?_)⟩
  · refine (hy Y hY hs).trans
      ((mul_le_mul hh h₁ (norm_nonneg _) (mul_nonneg hd (exp_pos _).le)).trans_eq ?_)
    rw [mul_assoc,← exp_add,show -(L^2) + L^2/4 = -(3/4)*L^2 by ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [sq_nonneg L])) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
