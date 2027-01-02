module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Direction
import Mathlib.Tactic.NormNum

/-! The four normalized limits recover the complex response at the prepared state itself. -/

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

variable {X : ℕ → H →L[ℂ] H} {a : ℂ}

theorem response_limit (hΩ : ‖Ω‖ = 1) (hf : Fast.Test M Ω F P m)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hz : ⟪Ω,z⟫_ℂ = 0) (hp : Prepared M.commutant Ω z A)
    (h : ∀ n : ℕ, Trial M Ω z A (k+n) (X n)) (ha : ‖a‖ ≤ 1) :
    Tendsto (fun n => response (Echo.weight F) Ω (a • X n Ω)) atTop
      (𝓝 (response (Echo.weight F) Ω (a • z))) := by
  have ht := weight_limit hΩ hf hA hk hz hp h ha
  have hs := weight_limit hΩ hf hA hk hz hp h (a := -a) (by rwa [norm_neg])
  simp only [neg_smul,← sub_eq_add_neg] at hs
  exact (ht.sub hs).div_const _

theorem value_limit (hΩ : ‖Ω‖ = 1) (hf : Fast.Test M Ω F P m)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hz : ⟪Ω,z⟫_ℂ = 0) (hp : Prepared M.commutant Ω z A)
    (h : ∀ n : ℕ, Trial M Ω z A (k+n) (X n)) :
    Tendsto (fun n => Echo.value F Ω (X n Ω)) atTop (𝓝 (Echo.value F Ω z)) := by
  have h₁ := response_limit hΩ hf hA hk hz hp h (a := 1/2) (by norm_num)
  have h₂ := response_limit hΩ hf hA hk hz hp h (a := I/2)
    (by rw [norm_div,Complex.norm_I]; norm_num)
  exact ((Complex.continuous_ofReal.tendsto _).comp h₁).sub
    (((Complex.continuous_ofReal.tendsto _).comp h₂).const_mul I)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
