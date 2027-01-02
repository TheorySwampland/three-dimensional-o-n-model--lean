module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All members of an exponentially accurate sequence have preparations at a common rate. Below the requested accuracy, use the preparation of the limit instead. -/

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

theorem Trial.uniform (h : Trial M Ω z A k Y) (hz : Prepared M.commutant Ω z A)
    (hA : 1 ≤ A) : Prepared M.commutant Ω (Y Ω) (2*A) := by
  intro s hs
  have ha := zero_le_one.trans hA
  rcases le_total k (2*s) with ht|ht
  · refine ⟨Y,h.remote,h.norm.trans (exp_le_exp.mpr ?_),?_⟩
    · exact (mul_le_mul_of_nonneg_left ht ha).trans_eq (by ring)
    rw [sub_self,norm_zero]
    exact (exp_pos _).le
  have he : ‖Y Ω-z‖ ≤ exp (-(2*s)) := by
    rw [norm_sub_rev]
    exact h.error.trans (exp_le_exp.mpr (neg_le_neg ht))
  exact ((hz _ (by linarith only [hs] : 1 ≤ 2*s)).shift he).bound
    (by rw [show A*(2*s) = 2*A*s by ring]) (double_error hs)

theorem translated (hΩ : ‖Ω‖ = 1) (hz : Prepared M.commutant Ω y A) (hA : 1 ≤ A)
    {a : ℂ} (ha : ‖a‖ ≤ 1) :
    Prepared M.commutant Ω (Ω+a • y) (A+1) := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  intro s hs
  obtain ⟨W,hw,hn,he⟩ := hz _ hs
  refine ⟨1+a • W,add_mem (one_mem _) (M.commutant.toStarSubalgebra.smul_mem hw _),?_,?_⟩
  · refine (norm_add_le ..).trans ?_
    rw [CStarRing.norm_one,norm_smul,add_mul,one_mul,exp_add]
    have h₁ := one_le_exp (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hs))
    have h₂ : 2 ≤ exp s := by linarith only [hs,add_one_le_exp s]
    have h₃ := (mul_le_of_le_one_left (norm_nonneg W) ha).trans hn
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (exp_pos (A*s)).le]
  rw [_root_.add_apply,one_apply_eq_self,_root_.smul_apply,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans he

theorem normalized (h : Prepared M.commutant Ω x A) (hA : 1 ≤ A) (hx : 1/2 ≤ ‖x‖) :
    Prepares M Ω (Read.Mix.direction x) (6*(A*(2+1)+2+1)) := by
  have hp : 0 < ‖x‖ := by linarith only [hx]
  have hh : ‖(‖x‖ : ℂ)⁻¹‖ ≤ (2:ℝ) := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,← one_div,div_le_iff₀ hp]
    linarith only [hx]
  have h₁ := (h.scale hh).ready (by linarith only [hA])
    (Read.Mix.norm_direction (norm_pos_iff.mp hp))
  have h₂ := h₁.prepares
  rw [VonNeumannAlgebra.commutant_commutant] at h₂
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
