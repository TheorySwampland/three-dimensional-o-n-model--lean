module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction

/-! Chord and amplitude errors with fixed signs, os/vector/patch.md,
lines 41–45. Both errors are controlled by the same balance coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open AxialComparison (signedCoordinate otherBlock)
open Amplitude (direction read profile profile_in)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

variable {D Λ : Finset Site} {ρ : Site → ℝ}

theorem dist_direction {V : Type} (t v : V → I) (b c : V → Bool) (i : V) :
    dist (direction t b c i) (direction v b c i) ≤ |balance (t i) - balance (v i)| := by
  have hs (s : Bool) : |sign s| = 1 := by cases s <;> simp [sign]
  change dist (direction t b c i : ℂ) (direction v b c i : ℂ) ≤ _
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  rw [Complex.sub_re, Complex.sub_im]
  change |signedCoordinate t b i - signedCoordinate v b i| +
    |signedCoordinate (otherBlock t) c i - signedCoordinate (otherBlock v) c i| = _
  simp only [signedCoordinate, ← sub_mul, abs_mul, hs, mul_one]
  exact abs_sqrt_add_abs_sqrt (t i) (v i)

theorem read_direction (h : D ⊆ Λ) (t : ↥Λ → I) (b c : ↥Λ → Bool) :
    read h (direction t b c) = direction (read h t) (read h b) (read h c) := rfl

theorem abs_profile_sub (hρ : 0 ≤ ρ) (hb : ∀ x, ρ x ≤ 1)
    (c d : Site → ℝ) (t v : ↥D → I) (i : ↥D) :
    |profile ρ c t i - profile ρ c v i| +
      |profile ρ d (otherBlock t) i - profile ρ d (otherBlock v) i| ≤
      |balance (t i) - balance (v i)| := by
  simp only [profile_in _ _ _ i.property, ← mul_sub, abs_mul, abs_of_nonneg (hρ i)]
  rw [← mul_add]
  refine (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hb i)).trans_eq ?_
  exact abs_sqrt_add_abs_sqrt (t i) (v i)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
