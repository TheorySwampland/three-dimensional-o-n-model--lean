module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Cutoff

/-! Every nonzero potential or masked edge and both ends of the associated
steps lie inside the weak-field band and the selected time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)}
  {φ w : ZMod L.val → ℝ} {d : ZMod L.val} {j x y : Cube L}

def region (H : Finset (Cube L)) (n : ℕ) (d : ZMod L.val) : Finset (Cube L) :=
  H.filter fun z => level (z 2 + d) ≤ 5*n

theorem region_mem (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (hx : w (x 2 + d) ≠ 0) (hj : φ (x 0) ≠ φ (j 0))
    (hd : level (x 0 - j 0) ≤ n) (hxy : radius (x-y) ≤ 1) :
    y ∈ region H n d := by
  apply Finset.mem_filter.mpr
  constructor
  · have h₁ := coord_le hxy 0
    by_cases he : φ (x 0) = φ (y 0)
    · apply h.mem (t := j 0)
      · have h₂ := level_triangle (j 0) (x 0) (y 0)
        rw [level_sub_comm (j 0) (x 0)] at h₂
        omega
      exact fun e => hj (he.trans e.symm)
    exact h.mem (by omega) he
  · have h₁ := level_add_le ((y 2+d)-(x 2+d)) (x 2+d)
    rw [sub_add_cancel, add_sub_add_right_eq_sub, level_sub_comm (y 2) (x 2)] at h₁
    have h₂ := coord_le hxy 2
    have h₃ : ¬ 3*n ≤ level (x 2+d) := fun hl => hx (hw.off _ hl)
    omega

theorem potential_support (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (hp : potential n w d φ j x ≠ 0) (hxy : radius (x-y) ≤ 1) :
    y ∈ region H n d := by
  rw [potential, cutoff, mul_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero] at hp
  exact region_mem hn hw h hp.1.1 hp.2
    (le_of_not_ge fun hd => hp.1.2 (a_eq_zero hn hd)) hxy

theorem self_near (x : Cube L) : radius (x-x) ≤ 1 := by simp

theorem masked_support (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (hm : w (x 2 + d) * (φ (y 0) - φ (x 0)) ≠ 0) (hxy : radius (x-y) ≤ 1) :
    x ∈ region H n d ∧ y ∈ region H n d := by
  rw [mul_ne_zero_iff, sub_ne_zero] at hm
  have hd : level (x 0 - y 0) ≤ n := (coord_le hxy 0).trans hn
  exact ⟨region_mem hn hw h hm.1 (Ne.symm hm.2) hd (self_near x),
    region_mem hn hw h hm.1 (Ne.symm hm.2) hd hxy⟩

theorem residual_support (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (hxy : radius (x-y) ≤ 1)
    (he : w (x 2 + d) * (φ (y 0) - φ (x 0)) -
      (potential n w d φ j y - potential n w d φ j x) ≠ 0) :
    x ∈ region H n d ∧ y ∈ region H n d := by
  by_cases hx : potential n w d φ j x = 0
  · by_cases hy : potential n w d φ j y = 0
    · rw [hx, hy, sub_zero, sub_zero] at he
      exact masked_support hn hw h he hxy
    exact ⟨potential_support hn hw h hy (by rw [radius_sub_comm]; exact hxy),
      potential_support hn hw h hy (self_near y)⟩
  exact ⟨potential_support hn hw h hx (self_near x), potential_support hn hw h hx hxy⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
