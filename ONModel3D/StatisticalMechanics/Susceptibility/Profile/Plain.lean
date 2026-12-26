module

public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Coset

/-! A real angular test which measures the second moment in the first coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile

open Finset PhaseDiagram.Threshold Window
variable {p a n : ℕ} {L : Side} {w ε : ℝ}

theorem interval_lower [NeZero p] (F : ZMod p → ℝ) (hF : ∀ x, 0 ≤ F x) {u v : ℕ}
    (hv : v ≤ p) {B : ℝ} (h : ∀ t ∈ Ico u v, B ≤ F t) :
    ((v-u:ℕ):ℝ) * B ≤ ∑ z, F z := by
  have hi : Set.InjOn (fun t : ℕ => (t : ZMod p)) (↑(Ico u v)) := by
    intro s hs t ht e
    have hs' := (mem_Ico.mp hs).2.trans_le hv
    have ht' := (mem_Ico.mp ht).2.trans_le hv
    simpa only [ZMod.val_natCast_of_lt hs', ZMod.val_natCast_of_lt ht'] using congrArg ZMod.val e
  calc
    _ = ∑ _ ∈ Ico u v, B := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Ico u v, F t := sum_le_sum h
    _ = ∑ x ∈ (Ico u v).image (fun t : ℕ => (t:ZMod p)), F x := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hF x)

def plain (t : ZMod p) : ℝ := level t

theorem plain_slope (L : Side) (t : ZMod L.val) : |plain (t+1) - plain t| ≤ 1 := by
  have h := abs_level_sub_le (t+1) t
  rw [show t+1-t = 1 by abel, level_one L, Nat.cast_one] at h
  exact h

theorem plain_shift {d t : ℕ} (hd : d ≤ p / 2) (ht : t ≤ p / 8) :
    (d:ℝ)^2 / 9 ≤ increment 1 plain (d : ZMod p) t := by
  have h1 : t ≤ p / 2 := by omega
  have h : d ≤ 3 * (level ((t:ZMod p) + (d:ZMod p)) - t) := by
    by_cases he : t + d ≤ p / 2
    · rw [← Nat.cast_add, level_natCast he]
      omega
    have h2 : level (d : ZMod p) ≤ level ((t:ZMod p) + (d:ZMod p)) + level (t:ZMod p) := by
      simpa only [show (t:ZMod p) + (d:ZMod p) - t = d by abel] using level_sub_le ((t:ZMod p) + (d:ZMod p)) t
    rw [level_natCast hd, level_natCast h1] at h2
    omega
  simp only [increment, plain, Pi.one_apply, one_mul, level_natCast h1]
  by_cases hd' : d = 0
  · rw [hd', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact sq_nonneg _
  have hl : (d:ℝ) + 3 * t ≤ 3 * (level ((t:ZMod p) + (d:ZMod p)) : ℝ) := by
    exact_mod_cast (show d + 3*t ≤ 3*level ((t:ZMod p) + (d:ZMod p)) by omega)
  have hh := sq_le_sq₀ (by positivity : (0:ℝ) ≤ d)
    (show (0:ℝ) ≤ 3 * ((level ((t:ZMod p) + (d:ZMod p)):ℝ) - t) by linarith)
  nlinarith only [(hh.mpr (by linarith))]

theorem plain_circle [NeZero p] (d : ZMod p) :
    (p:ℝ) * (level d : ℝ)^2 ≤ 72 * ∑ t, increment 1 plain d t := by
  rw [← sum_increment_level]
  have hp := NeZero.pos p
  have hi := interval_lower (increment 1 plain (level d : ZMod p))
    (increment_nonneg zero_le_one _ _) (u := 0) (v := p/8+1) (by omega)
    (fun t ht => plain_shift (ZMod.natAbs_valMinAbs_le d) (by have := mem_Ico.mp ht; omega))
  rw [Nat.sub_zero] at hi
  have hx : (p:ℝ) ≤ 8 * (↑(p/8 + 1:ℕ) : ℝ) := by exact_mod_cast (show p ≤ 8 * (p/8+1) by omega)
  nlinarith only [hi, mul_le_mul_of_nonneg_right hx (sq_nonneg (level d:ℝ))]

theorem plain_cube (d : Cube L) :
    Fintype.card (Cube L) * (level (d 0) : ℝ)^2 ≤
      72 * ∑ x : Cube L, (plain (x 0) - plain ((x + d) 0))^2 := by
  let ρ : Cube L →+ ZMod L.val := ⟨⟨fun x => x 0, rfl⟩, fun _ _ => rfl⟩
  have hs : Function.Surjective ρ := fun x => ⟨fun _ => x,rfl⟩
  have h := quotient_lower ρ hs _ (plain_circle (d 0))
  simp only [increment, Pi.one_apply, one_mul] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile
end
