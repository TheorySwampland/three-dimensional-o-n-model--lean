module

public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Plain

/-! A periodic weak-field band. Both profiles are pulled back along the same cyclic quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile

open Finset PhaseDiagram.Threshold Window
variable {p a n : ℕ} {L : Side} {w ε : ℝ}

theorem level_cast [NeZero p] [NeZero n] (hd : p ∣ n) (z : ZMod n)
    (h : level z ≤ p/2) :
    level (ZMod.castHom hd (ZMod p) z) = level z := by
  let ρ := ZMod.castHom hd (ZMod p)
  have hl : (level z : ZMod n) = if z.val ≤ n / 2 then z else -z :=
    ZMod.natCast_natAbs_valMinAbs z
  have he := congrArg ρ hl
  rw [map_natCast, apply_ite ρ, map_neg] at he
  have ht := level_natCast h
  rw [he] at ht
  split_ifs at ht
  · exact ht
  rwa [level_neg] at ht

theorem level_cast_le [NeZero p] [NeZero n] (hd : p ∣ n) (z : ZMod n) :
    level (ZMod.castHom hd (ZMod p) z) ≤ level z := by
  rcases le_or_gt (level z) (p/2) with h|h
  · exact (level_cast hd z h).le
  exact (ZMod.natAbs_valMinAbs_le _).trans h.le

def pull (hd : p ∣ L.val) (g : ZMod p → ℝ) (t : ZMod L.val) : ℝ :=
  g (ZMod.castHom hd (ZMod p) t)

theorem pull_lip [NeZero p] (hd : p ∣ L.val) {g : ZMod p → ℝ}
    (hg : ∀ s t, |g s - g t| ≤ (level (s-t) : ℝ)) (s t : ZMod L.val) :
    |pull hd g s - pull hd g t| ≤ (level (s-t) : ℝ) := by
  refine (hg _ _).trans ?_
  rw [← map_sub]
  exact_mod_cast level_cast_le hd _

def signed (a : ℕ) (t : ZMod p) : ℝ := plain t - 16*a

def dist (a : ℕ) (t : ZMod p) : ℝ := |signed a t|

def ramp (a : ℕ) (w : ℝ) (t : ZMod p) : ℝ := min (max (signed a t) 0) w

def probe (a : ℕ) (ε : ℝ) (t : ZMod p) : ℝ :=
  if dist a t < 2*a then ε else 1

theorem signed_lip (a : ℕ) (s t : ZMod p) :
    |signed a s - signed a t| ≤ (level (s-t) : ℝ) := by
  rw [signed, signed, sub_sub_sub_cancel_right]
  exact abs_level_sub_le _ _

theorem dist_lip (a : ℕ) (s t : ZMod p) :
    |dist a s - dist a t| ≤ (level (s-t) : ℝ) :=
  (abs_abs_sub_abs_le _ _).trans (signed_lip a s t)

theorem ramp_lip (a : ℕ) (w : ℝ) (s t : ZMod p) :
    |ramp a w s - ramp a w t| ≤ (level (s-t) : ℝ) := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_max_sub_max_le_abs _ _ _).trans (signed_lip a s t))
    (by rw [sub_self, abs_zero]; positivity)

theorem ramp_slope [NeZero p] (hd : p ∣ L.val) (a : ℕ) (w : ℝ) (t : ZMod L.val) :
    |pull hd (ramp a w) (t+1) - pull hd (ramp a w) t| ≤ 1 := by
  have h := pull_lip hd (ramp_lip a w) (t+1) t
  rw [show t+1-t = 1 by abel, level_one L, Nat.cast_one] at h
  exact h

theorem probe_range (a : ℕ) (hε : ε ≤ 1) (t : ZMod p) : ε ≤ probe a ε t ∧ probe a ε t ≤ 1 := by
  unfold probe
  split <;> simp [hε]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile
end
