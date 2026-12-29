module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Relative

/-! The plate area compensates for the harmonic decrease of its
amplitude, with a uniform choice of the larger dyadic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Threshold (free_at_chi)

local notation "ν₀" => XY.freeState betaChi

theorem choose {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ i : ℕ, unit (2^i) ≤ δ * unit (2^(i+k+3)) := by
  obtain ⟨F,_,hF⟩ := Point.harmonic free_at_chi
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (F/δ))).exists
  let B := (2:ℝ)^(m+2)
  have hB : 0 < B := by positivity
  have hFB : F ≤ δ * B := by
    have h := (div_le_iff₀ hδ).mp (hm.trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right m 2)))
    simpa only [B,mul_comm] using h
  refine ⟨2*m+1,fun i => ?_⟩
  let r : ℕ := 2^i
  let t : ℕ := 2^(i+(2*m+1)+3)
  have hr : 0 < (r:ℝ) := by positivity
  have ht : (t:ℝ) = (r:ℝ) * B^2 := by
    simp only [t,r,B,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    rw [← pow_add]
    congr 1
    omega
  have hrt : r ≤ t := by
    unfold r t
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hratio : (r:ℝ)/t = (B^2)⁻¹ := by
    rw [ht]
    field_simp
  have hp : ((B^2)⁻¹)^(-(3/2):ℝ) = B^3 := by
    rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hB.le]
    norm_num only [Nat.cast_ofNat, show (2:ℝ)*(-(3/2):ℝ) = -3 by norm_num]
    rw [Real.rpow_neg hB.le,inv_inv,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have ha := hF t r (one_le_pow₀ one_le_two) hrt
  rw [hratio,hp] at ha
  change unit r ≤ δ * unit t
  unfold unit
  calc
    _ ≤ (r:ℝ)^2 * (F * B^3 * amplitude ν₀ t) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ ≤ (r:ℝ)^2 * ((δ*B) * B^3 * amplitude ν₀ t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFB (by positivity))
          (amplitude_pos free_at_chi _).le) (sq_nonneg _)
    _ = _ := by rw [ht]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
