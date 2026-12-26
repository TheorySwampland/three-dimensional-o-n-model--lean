module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Level

/-! A Lipschitz bound and a locality bound on the first coordinate cycle.
Only the steps inside the relevant periodic ball are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)} {φ : ZMod L.val → ℝ}

theorem level_natCast_le (L : Side) (k : ℕ) : level (k : ZMod L.val) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (level_add_le _ _).trans (Nat.add_le_add ih (level_one L).le)

theorem shift_le (x : ZMod L.val) (k : ℕ)
    (h : ∀ z, level (x-z) ≤ k → |φ (z+1) - φ z| ≤ A) :
    |φ (x+k) - φ x| ≤ A * k ∧ |φ (x-k) - φ x| ≤ A * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hp,hm⟩ := ih fun z hz => h z (Nat.le_succ_of_le hz)
    have hp' := h (x+k) (by
      rw [level_sub_comm, add_sub_cancel_left]
      exact Nat.le_succ_of_le (level_natCast_le L k))
    have hm' := h (x-(k+1 : ℕ)) (by
      rw [sub_sub_cancel]
      exact level_natCast_le L (k+1))
    rw [Nat.cast_succ, show x - ((k : ZMod L.val)+1)+1 = x-k by abel, abs_sub_comm] at hm'
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    constructor
    · exact (abs_sub_le _ (φ (x+k)) _).trans (by linarith only [hp', hp])
    · exact (abs_sub_le _ (φ (x-k)) _).trans (by linarith only [hm', hm])

theorem cycle_le (x y : ZMod L.val)
    (h : ∀ z, level (x-z) ≤ level (y-x) → |φ (z+1) - φ z| ≤ A) :
    |φ y - φ x| ≤ A * level (y-x) := by
  obtain ⟨hp,hm⟩ := shift_le x (level (y-x)) h
  rcases Int.natAbs_eq (y-x).valMinAbs with hs | hs
  · have e := congrArg (fun m : ℤ => (m : ZMod L.val)) hs
    simp only [ZMod.coe_valMinAbs, Int.cast_natCast] at e
    change y - x = (level (y-x) : ZMod L.val) at e
    rw [show x + (level (y-x) : ZMod L.val) = y by rw [← e]; abel] at hp
    exact hp
  · have e := congrArg (fun m : ℤ => (m : ZMod L.val)) hs
    simp only [ZMod.coe_valMinAbs, Int.cast_neg, Int.cast_natCast] at e
    change y - x = -(level (y-x) : ZMod L.val) at e
    rw [show x - (level (y-x) : ZMod L.val) = y by rw [sub_eq_add_neg, ← e]; abel] at hm
    exact hm

/-- A first-coordinate gradient with bound A, together with a band
containing its support and the margin needed for spatial truncation. -/
structure Band (n : ℕ) (A : ℝ) (H : Finset (Cube L)) (φ : ZMod L.val → ℝ) : Prop where
  nonneg : 0 ≤ A
  step : ∀ z, |φ (z+1) - φ z| ≤ A
  support : ∀ x : Cube L, ∀ z, φ (z+1) ≠ φ z → level (x 0-z) ≤ 3*n+2 → x ∈ H

theorem Band.delta (h : Band n A H φ) (x y : ZMod L.val) :
    |φ y - φ x| ≤ A * level (y-x) :=
  cycle_le x y fun z _ => h.step z

theorem Band.mem (h : Band n A H φ) {x : Cube L} {t : ZMod L.val}
    (ht : level (t-x 0) ≤ 3*n+2) (hne : φ t ≠ φ (x 0)) : x ∈ H := by
  by_contra hx
  have he : |φ t - φ (x 0)| ≤ 0 * (level (t-x 0) : ℝ) := by
    refine cycle_le _ _ fun z hz => ?_
    have e : φ (z+1) = φ z := by
      by_contra hne'
      exact hx (h.support _ z hne' (hz.trans ht))
    rw [e, sub_self, abs_zero]
  rw [zero_mul] at he
  exact hne (sub_eq_zero.mp (abs_nonpos_iff.mp he))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
