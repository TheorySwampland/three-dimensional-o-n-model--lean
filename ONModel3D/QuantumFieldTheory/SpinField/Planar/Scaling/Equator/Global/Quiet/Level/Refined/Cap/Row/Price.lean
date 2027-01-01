module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the comparison for the normalized tilted preparation,
then restore the mean. The remaining error is exponentially small
in the price parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open Real
open Cap.Local (response)
open Refined.Blend (Affine Polynomial Price loss loss_pos)
open Read.Align (Close)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y : H →L[ℂ] H} {b s P : ℝ} {F : H → ℝ} {m : ℕ}

theorem tilt_price [Nontrivial H] (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1)
    (hy : Y ∈ M.commutant) (hs : star Y = Y) (hn : ‖Y‖ ≤ 1)
    (hc : Control M Ω Y b) (hb : 0 ≤ b) (hp : Price M Ω F P (exp (-s)))
    (hP : 0 ≤ P) (ht : 1 ≤ s) :
    |response F Ω (centered Ω Y Ω)| ≤ 40*P*(b+2*exp (-s)) := by
  have hm : Control M Ω Y (min b 1) := fun A ha hz =>
    le_min (hc _ ha hz) (control hΩ hn A ha hz)
  obtain ⟨Z,hZ,h₁,h₂,he,hv⟩ := tilt h hΩ (centered_mem hy Ω) (centered_self hs Ω)
    (centered_norm hΩ hn) (centered_zero hΩ hs) (hm.centered hΩ)
  let ε := max (min b 1) (2*exp (-s))
  have h₃ : 2*exp (-s) ≤ ε := le_max_right _ _
  have h₄ : 0 < exp (-s) := exp_pos _
  have hu : ε ≤ 1 := by
    refine max_le (min_le_right _ _) ?_
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    linarith only [Real.add_one_le_exp s,ht]
  have hd : exp (-s) ≤ ε := by linarith only [h₃,h₄]
  rw [← hv]
  refine (Blend.compare h hp hΩ hZ h₂ hP (h₄.trans_le hd) hu h₄ hd
    ((mul_le_mul_of_nonneg_right h₁ h₄.le).trans h₃)
    (fun A ha hz => (he A ha hz).trans (le_max_left _ _))).trans ?_
  exact mul_le_mul_of_nonneg_left (max_le ((min_le_left b _).trans
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left hb)) (by positivity)

theorem price (h : Affine M Ω F) (hΩ : ‖Ω‖ = 1)
    (hy : Y ∈ M.commutant) (hs : star Y = Y) (hn : ‖Y‖ ≤ 1)
    (hc : Control M Ω Y b) (hb : 0 ≤ b) (hp : Polynomial M Ω F P m)
    (hP : 0 ≤ P) (ht : 1 ≤ s) :
    |response F Ω (Y Ω)| ≤ 162 * P * loss s m * (b+exp (-s)) := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hl := loss_pos ht m
  have he := hp.price h hP ht
  have hu := tilt_price h hΩ hy hs hn hc hb he (mul_nonneg hP hl.le) ht
  rw [response_centered h hy,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  have hv : |F Ω| ≤ P*loss s m * 2 := by
    have hh := he _ (one_mem _)
    rw [one_apply_eq_self,CStarRing.norm_one,hΩ,one_pow,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by
      have hm : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith only [ht])
      linarith only [pow_le_one₀ (exp_pos _).le hm (n := 4)]) (mul_nonneg hP hl.le))
  have hz : |bias Ω Y * F Ω| ≤ b*(P*loss s m*2) := by
    rw [abs_mul]
    exact mul_le_mul hc.bias hv (abs_nonneg _) hb
  have hj := abs_sub_le (response F Ω (Y Ω)) (bias Ω Y*F Ω) 0
  rw [sub_zero,sub_zero] at hj
  linarith only [hu,hz,hj,mul_nonneg (mul_nonneg hP hl.le) hb,
    mul_nonneg (mul_nonneg hP hl.le) (exp_pos (-s)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
