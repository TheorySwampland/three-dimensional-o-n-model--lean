module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! For r at most the eighth power of n, the volume is at most n^27.
After the amplitude cutoff, the required power of the pair estimate
also pays for the two missing amplitudes and the full wall sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm

variable {β : ℝ} {n r : ℕ}

def cutoff (n P : ℕ) := 1 / (n:ℝ)^(P+28)

def pairPower (P : ℕ) := (P+28)*2 + 27 + (P+1)

private theorem volume (hn : 3 ≤ n) (hr : r ≤ n^8) :
    ((box r).card : ℝ) ≤ (n:ℝ)^27 := by
  have h₁ : 1 ≤ n^8 := one_le_pow₀ (by omega)
  have h₂ : 2*r+1 ≤ n^9 := by
    rw [pow_succ]
    exact (show 2*r+1 ≤ n^8*3 from by omega).trans (Nat.mul_le_mul_left _ hn)
  rw [PhaseDiagram.Pressure.box_card]
  exact_mod_cast (Nat.pow_le_pow_left h₂ 3).trans_eq (pow_mul n 9 3).symm

theorem absorb (hβ : 0 ≤ β) (hn : 3 ≤ n) (hC : 12*β+1 ≤ (n:ℝ)) (hr : r ≤ n^8)
    (P : ℕ) :
    6 * β * ((box r).card + 1 : ℝ) * cutoff n P +
      (cutoff n P ^ 2)⁻¹ * ((Wire.wall r).card * (1 / (n:ℝ)^pairPower P)) ≤ 1 / (n:ℝ)^P := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' := zero_lt_one.trans_le hp
  have hb := volume hn hr
  have hw : ((Wire.wall r).card:ℝ) ≤ (n:ℝ)^27 :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hb
  have hv : (box r).card + (1:ℝ) ≤ 2 * (n:ℝ)^27 := by
    rw [two_mul]
    exact add_le_add hb (one_le_pow₀ hp)
  have hd : 0 < cutoff n P := by unfold cutoff; positivity
  refine le_trans (b := 6 * β * (2 * (n:ℝ)^27) * cutoff n P +
    (cutoff n P ^ 2)⁻¹ * ((n:ℝ)^27 * (1 / (n:ℝ)^pairPower P))) ?_ ?_
  · gcongr
  rw [cutoff, pairPower, pow_add _ ((P+28)*2+27), pow_add _ ((P+28)*2),
    pow_mul, pow_add _ P 28, pow_succ _ P]
  field_simp
  linarith only [hC]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm
end
