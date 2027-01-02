module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A comparison between consecutive operator preparations uses the same real vector at both endpoints. Only the difference of the prepared vectors is charged. -/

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

structure Trial (M : VonNeumannAlgebra H) (Ω z : H) (A k : ℝ) (Y : H →L[ℂ] H) : Prop where
  remote : Y ∈ M.commutant
  norm : ‖Y‖ ≤ exp (A*k)
  error : ‖z-Y Ω‖ ≤ exp (-k)

theorem Trial.norm_next (h : Trial M Ω z A k Y) (hA : 1 ≤ A) :
    ‖Y‖ ≤ exp (A*(k+1)) :=
  h.norm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hA)))

theorem Trial.read (h : Trial M Ω z A k Y) (p : Point M Ω F A P m k x)
    (hA : 1 ≤ A) (hk : 1 ≤ k) :
    ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω (Y Ω)‖ ≤ 3 * size A P m k * exp (-k) := by
  have hh := p.short hA hk h.remote (h.norm_next hA)
  have hs := (norm_nonneg _).trans p.norm
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,Y Ω⟫_ℂ _).trans ?_
  rw [← inner_sub_right]
  refine (add_le_add ((norm_inner_le_norm ..).trans
    (mul_le_mul p.norm h.error (norm_nonneg _) hs)) hh).trans_eq ?_
  ring

theorem step (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hf : Fast.Test M Ω F P m) (hp : 0 ≤ P) (hA : 1 ≤ A) (hk : 1 ≤ k)
    (h : Trial M Ω z A k Y) (g : Trial M Ω z A (k+1) W) :
    ‖2 * Echo.value F Ω (Y Ω) - 2 * Echo.value F Ω (W Ω)‖ ≤
      6 * coefficient A P m * Refined.Transfer.weight m k := by
  obtain ⟨x,_,hx⟩ := point u v hΩ hf hp hA hk
  have hy := h.read hx hA hk
  rw [norm_sub_rev] at hy
  have hw := hx.short hA hk g.remote g.norm
  have he := g.error.trans (exp_le_exp.mpr
    (neg_le_neg (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1))))
  have hs := (norm_nonneg _).trans hx.norm
  have hv : ‖⟪x,z⟫_ℂ - 2 * Echo.value F Ω (W Ω)‖ ≤ 3 * size A P m k * exp (-k) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,W Ω⟫_ℂ _).trans ?_
    rw [← inner_sub_right]
    refine (add_le_add ((norm_inner_le_norm ..).trans
      (mul_le_mul hx.norm he (norm_nonneg _) hs)) hw).trans_eq ?_
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪x,z⟫_ℂ _).trans ((add_le_add hy hv).trans_eq ?_)
  unfold size Refined.Transfer.weight
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
