module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A moment bound on the even prediction at a fixed enlargement is
sufficient for the deficit. Its exponent and the moment order are
unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}
open Angle

theorem deficit_moment {S G D F : Finset Site}
    (a : FreeReference ν μ D) (hc : F ⊆ S) (ha : neighborhood S \ S ⊆ G)
    (hs : S ⊆ D) (hd : G ⊆ D)
    (ht : 0 < harmonic betaChi μ S F 1) (hu : harmonic betaChi μ S F 1 ≤ 1 / 8)
    (ht' : 0 < harmonic betaChi μ D F 1) (hu' : harmonic betaChi μ D F 1 ≤ 1 / 8)
    (hp : Even p) (hp' : p ≠ 0) (hb : 0 ≤ B)
    (hv : (∫ σ, variation betaChi μ D G σ ^ p ∂η.toMeasure) ≤ B ^ p) :
    (∫ σ, (1 - fraction betaChi μ D F σ) ^ p ∂η.toMeasure) ≤
      (3 * B + 24 * harmonic betaChi μ D F 2) ^ p := by
  have hh := hc.trans hs
  have hw := harmonic_nonneg betaChi_pos.le μ hh 2
  have hf := fraction_le_one betaChi_pos.le (a.invariant F hh) (a.inside F hh).window hh ht'
  have he (σ) : 1 - fraction betaChi μ D F σ ≤
      1 * variation betaChi μ D G σ + 0 * 0 + 8 * harmonic betaChi μ D F 2 := by
    simpa only [one_mul, zero_mul, add_zero] using deficit a hc ha hs hd ht hu ht' hu' σ
  refine le_trans (integral_three_power η.toMeasure (a := 1) (b := 0)
    (c := 8 * harmonic betaChi μ D F 2) (A := B) (B := 0) (g := fun _ => 0)
    hp hp' (continuous_variation _ _ _ _) continuous_const zero_le_one le_rfl
    (by positivity) hb le_rfl (fun σ => sub_nonneg.mpr (hf σ)) he hv
    (by simp only [integral_const, probReal_univ, one_smul, le_refl])) ?_
  exact le_of_eq (by ring)

def predictionFactor (C B H : ℝ) (q : ℕ) := 3 * B * (C * ((q : ℝ) + 1) ^ 2) + 24 * H

theorem deficit_rate (a : Growth ν α C) (hl : 1 ≤ l) (hq : 1 ≤ q) (hd : q * l + 1 ≤ d)
    (hμ : FreeReference ν μ (move o (box d)))
    (hu : harmonic betaChi μ (move o (box (q * l))) (move o (box l)) 1 ≤ 1 / 8)
    (hu' : harmonic betaChi μ (move o (box d)) (move o (box l)) 1 ≤ 1 / 8)
    (hw : SecondRate ν o l d H)
    (hp : Even p) (hp' : p ≠ 0) (hb : 0 ≤ B)
    (hv : (∫ σ, variation betaChi μ (move o (box d)) (move o (box (q * l + 1))) σ ^ p
        ∂η.toMeasure) ≤ (B * (amplitude ν d / amplitude ν (q * l + 1))) ^ p) :
    (∫ σ, (1 - fraction betaChi μ (move o (box d)) (move o (box l)) σ) ^ p
        ∂η.toMeasure) ≤ (predictionFactor C B H q * (amplitude ν d / amplitude ν l)) ^ p := by
  have h₁ := Nat.le_mul_of_pos_left l hq
  have h₂ := Nat.le_of_succ_le hd
  have h₃ := h₁.trans h₂
  have hs := cube_inside o h₂
  have hx := first_pos a hl h₁ (hμ.mono hs)
  have hy := first_pos a hl h₃ hμ
  have ht := harmonic_nonneg betaChi_pos.le μ (cube_inside o h₃) 2
  have hz := amplitude_pos a.free
  have hu₀ := mul_nonneg hb (div_pos (hz d) (hz (q * l + 1))).le
  have h₄ := deficit_moment hμ (cube_inside o h₁)
    (Finset.sdiff_subset.trans (Prediction.surround o (q * l))) hs (cube_inside o hd)
    hx hu hy hu' hp hp' hu₀ hv
  refine h₄.trans (pow_le_pow_left₀ (by positivity) ?_ p)
  have he : amplitude ν d / amplitude ν (q * l + 1) =
      amplitude ν l / amplitude ν (q * l + 1) * (amplitude ν d / amplitude ν l) := by
    have hv := hz l
    field_simp
  rw [he, predictionFactor]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (enlarge a hl hq) (div_pos (hz d) (hz l)).le) hb, hw.actual μ h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
