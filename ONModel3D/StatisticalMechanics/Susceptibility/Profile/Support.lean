module

public import ONModel3D.StatisticalMechanics.Susceptibility.Profile.Band

/-! Control the support of the gradient and the distance to sources of full strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile

open Finset PhaseDiagram.Threshold Window
variable {p a n : ℕ} {L : Side} {w ε : ℝ}

def strip (hd : p ∣ L.val) (a : ℕ) (r : ℝ) : Finset (Cube L) :=
  univ.filter fun x => pull hd (dist a) (x 0) ≤ r

theorem mem_strip (hd : p ∣ L.val) (a : ℕ) (r : ℝ) (x : Cube L) :
    x ∈ strip hd a r ↔ pull hd (dist a) (x 0) ≤ r := by
  simp only [strip, mem_filter, mem_univ, true_and]

theorem signed_step [NeZero p] (hd : p ∣ L.val) (a : ℕ) (z : ZMod L.val) :
    |pull hd (signed a) (z+1) - pull hd (signed a) z| ≤ 1 := by
  have h := pull_lip hd (signed_lip a) (z+1) z
  rw [show z+1-z = 1 by abel, level_one L, Nat.cast_one] at h
  exact h

theorem ramp_active [NeZero p] (hd : p ∣ L.val) (a : ℕ) (hw : 0 ≤ w) {z : ZMod L.val}
    (h : pull hd (ramp a w) (z+1) ≠ pull hd (ramp a w) z) :
    pull hd (dist a) z ≤ w + 1 := by
  have hs := abs_le.mp (signed_step hd a z)
  change min (max (pull hd (signed a) (z+1)) 0) w ≠ min (max (pull hd (signed a) z) 0) w at h
  change |pull hd (signed a) z| ≤ w + 1
  apply abs_le.mpr
  constructor
  · by_contra! e
    exact h (by rw [max_eq_right (by linarith : pull hd (signed a) (z+1) ≤ 0),
      max_eq_right (by linarith : pull hd (signed a) z ≤ 0)])
  · by_contra! e
    exact h (by rw [min_eq_right ((show w ≤ pull hd (signed a) (z+1) by linarith).trans
      (le_max_left _ _)), min_eq_right ((show w ≤ pull hd (signed a) z by linarith).trans
      (le_max_left _ _))])

theorem strip_active [NeZero p] (hd : p ∣ L.val) (hw : 0 ≤ w) (ha : w + 3*n + 4 ≤ (a:ℝ))
    (x : Cube L) (z : ZMod L.val) (h : pull hd (ramp a w) (z+1) ≠ pull hd (ramp a w) z)
    (hx : level (x 0 - z) ≤ 3*n+2) : x ∈ strip hd a (a-1:ℝ) := by
  rw [mem_strip]
  have h1 := (abs_le.mp (pull_lip hd (dist_lip a) (x 0) z)).2
  have h2 : (level (x 0 - z):ℝ) ≤ 3*n+2 := by exact_mod_cast hx
  linarith only [h1,h2,ha,ramp_active hd a hw h]

theorem strip_step [NeZero p] (hd : p ∣ L.val) (a : ℕ)
    (x : Cube L) (hx : x ∈ strip hd a (a-1:ℝ)) (y : Cube L) (hy : radius (y-x) ≤ 1) :
    y ∈ strip hd a a := by
  rw [mem_strip] at hx ⊢
  have h1 := (abs_le.mp (pull_lip hd (dist_lip a) (y 0) (x 0))).2
  have h2 : (level (y 0 - x 0):ℝ) ≤ 1 := by
    exact_mod_cast (show level (y 0 - x 0) ≤ 1 from (level_le_radius (y-x) 0).trans hy)
  linarith only [h1,h2,hx]

theorem strip_weak [NeZero p] (hd : p ∣ L.val) (ε : ℝ) (x : Cube L) (hx : x ∈ strip hd a a)
    (y : Cube L) (hy : radius (y-x) < a) :
    pull hd (probe a ε) (y 0) = ε := by
  rw [mem_strip] at hx
  have h1 := (abs_le.mp (pull_lip hd (dist_lip a) (y 0) (x 0))).2
  have h2 : (level (y 0 - x 0):ℝ) < a := by
    exact_mod_cast (show level (y 0 - x 0) < a from (level_le_radius (y-x) 0).trans_lt hy)
  have e : pull hd (dist a) (y 0) < 2*a := by linarith only [h1,h2,hx]
  exact ite_eq_left e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Profile
end
