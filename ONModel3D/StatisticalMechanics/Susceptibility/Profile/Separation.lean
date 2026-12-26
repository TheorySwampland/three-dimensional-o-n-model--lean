module

public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Band

/-! Strong-field pairs across a ramp give an octave of the original transverse mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile

open Finset PhaseDiagram.Threshold Window
variable {p a n : ℕ} {L : Side} {w ε : ℝ}

theorem increment_eq {d t : ℕ} (hw : 0 ≤ w) (hwa : w ≤ a) (ε : ℝ)
    (ht : t ∈ Ico (12*a) (14*a)) (hd : 8*a ≤ d ∧ d < 16*a) :
    increment (probe a ε) (ramp a w) (d:ZMod (64*a)) t = w^2 := by
  obtain ⟨ht1,ht2⟩ := mem_Ico.mp ht
  have h1 : signed a (t:ZMod (64*a)) ≤ -(2*a:ℝ) := by
    simp only [signed,plain,level_natCast (show t ≤ 64*a/2 by omega)]
    have : (t:ℝ) ≤ 14*a := by exact_mod_cast ht2.le
    linarith
  have h2 : (2*a:ℝ) ≤ signed a ((t:ZMod (64*a)) + (d:ZMod (64*a))) := by
    rw [← Nat.cast_add, signed,plain, level_natCast (show t+d ≤ 64*a/2 by omega)]
    have : 20*(a:ℝ) ≤ ↑(t+d) := by exact_mod_cast (show 20*a ≤ t+d by omega)
    linarith
  have h3 := h1.trans (neg_nonpos.mpr (show (0:ℝ) ≤ 2*a by positivity))
  have h4 : w ≤ signed a ((t:ZMod (64*a)) + (d:ZMod (64*a))) := by linarith
  have h5 := (le_neg.mp h1).trans (neg_le_abs _)
  have h6 := h2.trans (le_abs_self _)
  simp only [increment,probe,dist,not_lt.mpr h5,not_lt.mpr h6,ite_false,
    ramp,max_eq_right h3,min_eq_left hw,max_eq_left (hw.trans h4),min_eq_right h4,one_mul,
    zero_sub,neg_sq]

theorem band_circle [NeZero (64*a)] (hw : 0 ≤ w) (hwa : w ≤ a) (hε : 0 ≤ ε)
    (d : ZMod (64*a)) (hd : 8*a ≤ level d ∧ level d < 16*a) :
    ((64*a:ℕ):ℝ) * w^2 ≤ 32 * ∑ t, increment (probe a ε) (ramp a w) d t := by
  have hp : 0 ≤ (probe a ε : ZMod (64*a) → ℝ) := by
    intro x
    change 0 ≤ probe a ε x
    unfold probe
    split <;> positivity
  rw [← sum_increment_level]
  have hi := interval_lower (increment (probe a ε) (ramp a w) (level d : ZMod (64*a)))
    (increment_nonneg hp _ _) (u := 12*a) (v := 14*a) (by omega)
    (fun _ ht => (increment_eq hw hwa ε ht hd).ge)
  rw [show 14*a-12*a = 2*a by omega] at hi
  push_cast at hi ⊢
  linarith only [hi]

theorem band_cube [NeZero (64*a)] (hd : 64*a ∣ L.val) (hw : 0 ≤ w) (hwa : w ≤ a)
    (hε : 0 ≤ ε) (d : Cube L) (h : 8*a ≤ level (d 0) ∧ level (d 0) < 16*a) :
    Fintype.card (Cube L) * w^2 ≤
      32 * ∑ x : Cube L, increment (pull hd (probe a ε)) (pull hd (ramp a w)) (d 0) (x 0) := by
  have he : level (projection L hd d) = level (d 0) := level_cast hd (d 0) (by omega)
  have hb := quotient_lower (projection L hd) (projection_onto L hd) _
    (band_circle hw hwa hε (projection L hd d) (by rwa [he]))
  simp only [increment, pull, map_add]
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile
end
