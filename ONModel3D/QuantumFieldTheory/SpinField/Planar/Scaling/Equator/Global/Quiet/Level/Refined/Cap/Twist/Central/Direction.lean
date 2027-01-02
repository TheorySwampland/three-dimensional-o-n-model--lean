module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Uniform
import Mathlib.Tactic.Linarith

/-! Orthogonality to the vacuum keeps every limiting perturbation nonzero. The approximating directions therefore have uniform preparation and satisfy the stability hypothesis. -/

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

theorem trial_limit (h : ∀ n : ℕ, Trial M Ω z A (k+n) (X n)) :
    Tendsto (fun n => X n Ω) atTop (𝓝 z) := by
  have ht : Tendsto (fun n : ℕ => exp (-(k+n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_left _ k tendsto_natCast_atTop_atTop))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) ht)
  rw [norm_sub_rev]
  exact (h n).error

omit [CompleteSpace H] in
theorem lower (hΩ : ‖Ω‖ = 1) (hz : ⟪Ω,z⟫_ℂ = 0) (a : ℂ) :
    1 ≤ ‖Ω+a • z‖ := by
  have he := norm_inner_le_norm Ω (Ω+a • z) (𝕜 := ℂ)
  rw [inner_add_right,inner_smul_right,hz,inner_self_eq_norm_sq_to_K,hΩ] at he
  simpa using he

theorem Trial.lower (h : Trial M Ω z A k Y) (hΩ : ‖Ω‖ = 1) (hz : ⟪Ω,z⟫_ℂ = 0)
    (hk : 1 ≤ k) (ha : ‖a‖ ≤ 1) :
    1/2 ≤ ‖Ω+a • Y Ω‖ := by
  have he : ‖Ω+a • z - (Ω+a • Y Ω)‖ ≤ 1/2 := by
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ha).trans h.error).trans
      (Refined.Transfer.neg_bound hk)
  linarith only [Central.lower hΩ hz a,norm_le_norm_sub_add (Ω+a • z) (Ω+a • Y Ω),he]

theorem weight_limit (hΩ : ‖Ω‖ = 1) (hf : Fast.Test M Ω F P m)
    (hA : 1 ≤ A) (hk : 1 ≤ k) (hz : ⟪Ω,z⟫_ℂ = 0) (hp : Prepared M.commutant Ω z A)
    (h : ∀ n : ℕ, Trial M Ω z A (k+n) (X n)) (ha : ‖a‖ ≤ 1) :
    Tendsto (fun n => Echo.weight F (Ω+a • X n Ω)) atTop (𝓝 (Echo.weight F (Ω+a • z))) := by
  let w n := Ω+a • X n Ω
  have hl : Tendsto w atTop (𝓝 (Ω+a • z)) := (trial_limit h).const_smul a |>.const_add _
  have he := norm_pos_iff.mp (zero_lt_one.trans_le (lower hΩ hz a))
  have ht n : 1/2 ≤ ‖w n‖ := (h n).lower hΩ hz
    (hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) ha
  have hr n := normalized (translated hΩ ((h n).uniform hp hA)
    (by linarith only [hA]) ha) (by linarith only [hA]) (ht n)
  have hd n := Read.Mix.norm_direction (norm_pos_iff.mp ((half_pos one_pos).trans_le (ht n)))
  have hu := hf.stable _ (Read.Mix.norm_direction he) hd hr (Read.Mix.direction_tendsto he hl)
  exact (hl.norm.pow 2).mul hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
