module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power
import Mathlib.Tactic.Positivity

/-! A component of the thermal heat is a component at every radius. Its single
norm bound therefore gives the bound at every radius as well. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open Real (exp)
open Set

namespace Heated

variable (S : Stage M D P Ω J C l p) (h : Heated M D P C (unitRadial J l p) m)
    {A : H →L[ℂ] H} {s d : ℝ}

local notation "K₁" => unitRadial J l p

omit [CompleteSpace H] in
private theorem mode_apply {x : H} (he : K₁ x = (exp (-d) : ℂ) • x) (ha : Commute A K₁) :
    K₁ (A x) = (exp (-d) : ℂ) • A x := by
  rw [← mul_apply_eq_comp,← ha.eq,mul_apply_eq_comp,he,map_smul]

include S in
private theorem radial_apply_mode {x : H} (he : K₁ x = (exp (-d) : ℂ) • x) (hs : s ∈ Ioc (0:ℝ) 1) :
    radial J l p s x = (s ^ d : ℝ) • x :=
  S.heats.radial_power (e := d) (he.trans (Complex.coe_smul _ _)) hs

include h S

theorem commute_radial (ha : Commute A K₁) (hs : s ∈ Ioc (0:ℝ) 1) : Commute A (radial J l p s) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f,hf,hx⟩ := h.resolve x
  refine (A.hasSum ((radial J l p s).hasSum hx)).unique
    (((radial J l p s).hasSum (A.hasSum hx)).congr_fun fun i => ?_)
  simp only [radial_apply_mode S (hf i) hs,radial_apply_mode S (mode_apply (hf i) ha) hs,
    ContinuousLinearMap.map_smul_of_tower]

theorem radial_bound (ha : Commute A K₁) (hb : ∀ x, ‖K₁ (A x)‖ ≤ exp (-d) * ‖A x‖)
    (hs : s ∈ Ioc (0:ℝ) 1) (x : H) : ‖radial J l p s (A x)‖ ≤ s ^ d * ‖A x‖ := by
  obtain ⟨f,hf,hx⟩ := h.resolve x
  let z (i : ℝ) := A (f i)
  have hz (i : ℝ) : K₁ (z i) = (exp (-i) : ℂ) • z i := mode_apply (hf i) ha
  let w (i : ℝ) := radial J l p s (z i)
  have hw (i : ℝ) : K₁ (w i) = (exp (-i) : ℂ) • w i := by
    unfold w
    rw [radial_apply_mode S (hz i) hs,← Complex.coe_smul,map_smul,hz,smul_comm]
  have he (i : ℝ) : ‖w i‖ ≤ s ^ d * ‖z i‖ := by
    unfold w
    rw [radial_apply_mode S (hz i) hs,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le i)]
    by_cases h₀ : z i = 0
    · rw [h₀,norm_zero,mul_zero,mul_zero]
    have h₁ : ‖K₁ (z i)‖ ≤ exp (-d) * ‖z i‖ := hb (f i)
    rw [hz,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h₁
    have h₂ := neg_le_neg_iff.mp (Real.exp_le_exp.mp (le_of_mul_le_mul_right h₁ (norm_pos_iff.mpr h₀)))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 h₂) (norm_nonneg _)
  have h₁ : HasSum z (A x) := A.hasSum hx
  have h₂ : HasSum w (radial J l p s (A x)) := (radial J l p s).hasSum h₁
  have hsd := Real.rpow_nonneg hs.1.le d
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsd (norm_nonneg _))).mp ?_
  refine le_of_tendsto_of_tendsto (h₂.norm.pow 2) ((h₁.norm.const_mul (s ^ d)).pow 2)
    (.of_forall fun t => ?_)
  change ‖∑ i ∈ t, w i‖ ^ 2 ≤ (s ^ d * ‖∑ i ∈ t, z i‖) ^ 2
  rw [h.norm_sum hw,mul_pow,h.norm_sum hz,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq (mul_pow _ _ _)

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
