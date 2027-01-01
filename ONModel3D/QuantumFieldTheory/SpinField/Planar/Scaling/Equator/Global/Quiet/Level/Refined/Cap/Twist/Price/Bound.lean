module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Perturbation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small vacuum conditional information controls the signed linear
response to centered tests in the commutant. The same response has a
Hilbert representative by the polynomial estimate on preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}

theorem centered (hΩ : ‖Ω‖ = 1) (hi : join (join D A) B ≤ M)
    (h : Affine M Ω (fee D A B Ω)) (h₀ : 0 < δ) (hd : δ ≤ 1)
    (hq : chargeAt Ω D (join D A) B ≤ ENNReal.ofReal (C * δ^2)) (hc : 0 ≤ C)
    (Y : Row.self M.commutant) (he : expect Ω Y.val = 0) :
    |Row.line h Y| ≤ (C+2)*δ*‖Y‖ := by
  by_cases hy : Y = 0
  · simp [hy]
  have hp := norm_pos_iff.mpr hy
  let s := δ / ‖Y‖
  have hs : 0 < s := div_pos h₀ hp
  have ht : ‖s • Y‖ ≤ δ := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact (div_mul_cancel₀ _ hp.ne').le
  have hh : expect Ω (s • Y).val = 0 := by
    change expect Ω (s • Y.val) = 0
    rw [← Complex.coe_smul,map_smul,he,smul_zero]
  have h₁ := lower hΩ hi h (s • Y) hh ht hd
  have h₂ := lower hΩ hi h (-(s • Y)) (by
    change expect Ω (-(s • Y).val) = 0
    rw [map_neg,hh,neg_zero]) (by rwa [norm_neg]) hd
  have hv : fee D A B Ω Ω ≤ C * δ^2 := by
    simp only [fee,Form.conditional,Form.information,Read.Mix.direction_unit hΩ,hΩ,one_pow,one_mul,
      Blend.vacuum_reading _ hΩ,add_zero,sub_zero]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hm : |Row.line h (s • Y)| ≤ (C+2)*δ^2 := by
    rw [map_neg] at h₂
    exact abs_le.mpr ⟨by linarith only [hv,h₁],by linarith only [hv,h₂]⟩
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hs] at hm
  refine (mul_le_mul_iff_right₀ hs).mp (hm.trans_eq ?_)
  rw [mul_comm s,mul_assoc,show ‖Y‖ * s = δ from mul_div_cancel₀ _ hp.ne']
  ring

open UniqueCFT.Modular (Cyclic)

def Reads (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (F : H → ℝ) (w : H) : Prop :=
  ∀ Y : Row.self M.commutant, response F Ω (Y.val Ω) = (⟪w,Row.opposite u v Y⟫_ℂ).re

theorem measured [TopologicalSpace.SeparableSpace H] {m : ℕ}
    (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (g : Growth M Ω D A B P m) (hp : 0 ≤ P) (h : Form.Triple D A B)
    (hi : join (join D A) B ≤ M) :
    ∃ w : H, ‖w‖ ≤ 162*(P+8)*Projection.budget (m+1) ∧ Reads u v (fee D A B Ω) w := by
  obtain ⟨w,hw,he,_⟩ := Row.vector u v (g.affine hΩ h hi) hΩ (g.polynomial hΩ hp hi) (by positivity)
  exact ⟨w,hw,fun Y => he _ Y.property.1 Y.property.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
