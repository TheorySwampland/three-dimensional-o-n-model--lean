module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Cycle

/-! Subtract the potential after centering at a visit j. Only the horizontal
distance from j is needed in the spatial cutoff. Its linear slope costs at
most the same truncated distance as the change of the time hat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)}
  {φ w : ZMod L.val → ℝ} {d : ZMod L.val} {j x y : Cube L}

def cutoff (n : ℕ) (w : ZMod L.val → ℝ) (d : ZMod L.val) (j x : Cube L) : ℝ :=
  w (x 2 + d) * a n (x 0 - j 0)

def potential (n : ℕ) (w : ZMod L.val → ℝ) (d : ZMod L.val) (φ : ZMod L.val → ℝ)
    (j x : Cube L) : ℝ :=
  cutoff n w d j x * (φ (x 0) - φ (j 0))

theorem coord_le {k : ℕ} (h : radius (x-y) ≤ k) (i : Fin 3) :
    level (x i - y i) ≤ k :=
  (level_le_radius (x-y) i).trans h

theorem cutoff_size (hn : 0 < n) (hw : Profile n w) (d : ZMod L.val) (j x : Cube L) :
    |cutoff n w d j x| ≤ 1 := by
  rw [cutoff, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw.size _)).trans ((a_profile L.val hn).size _)

theorem cutoff_zero (hn : 0 < n) (hd : n ≤ level (x 0 - j 0)) :
    cutoff n w d j x = 0 := by
  rw [cutoff, a_eq_zero hn hd, mul_zero]

theorem cutoff_sub (hn : 0 < n) (hw : Profile n w) (d : ZMod L.val) (j : Cube L)
    (hxy : radius (x-y) ≤ 1) :
    |cutoff n w d j x - cutoff n w d j y| ≤ 2 / (n : ℝ) := by
  have h₁ : |w (x 2 + d) - w (y 2 + d)| ≤ 1 / (n : ℝ) := by
    apply (hw.slope _ _).trans
    rw [add_sub_add_right_eq_sub]
    exact div_le_div_of_nonneg_right (by exact_mod_cast coord_le hxy 2) (by positivity)
  have h₂ : |a n (x 0 - j 0) - a n (y 0 - j 0)| ≤ 1 / (n : ℝ) := by
    apply ((a_profile L.val hn).slope _ _).trans
    rw [sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast coord_le hxy 0) (by positivity)
  rw [cutoff, cutoff]
  apply (abs_sub_le _ (w (y 2 + d) * a n (x 0 - j 0)) _).trans
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  calc
    _ ≤ 1 / (n : ℝ) * 1 + 1 * (1 / n) :=
      add_le_add (mul_le_mul h₁ ((a_profile L.val hn).size _) (abs_nonneg _) (by positivity))
        (mul_le_mul (hw.size _) h₂ (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem potential_size (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (j x : Cube L) : |potential n w d φ j x| ≤ A * n := by
  have hA := h.nonneg
  rw [potential, abs_mul]
  by_cases hd : n ≤ level (x 0 - j 0)
  · rw [cutoff_zero hn hd, abs_zero, zero_mul]
    positivity
  apply (mul_le_of_le_one_left (abs_nonneg _) (cutoff_size hn hw d j x)).trans
  exact (h.delta _ _).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_ge hd) hA)

theorem cutoff_cost (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (j : Cube L) (hxy : radius (x-y) ≤ 1) :
    |(cutoff n w d j x - cutoff n w d j y) * (φ (x 0) - φ (j 0))| ≤
      2 * A * weight n (radius (x-j)) := by
  have hA := h.nonneg
  by_cases hd : level (x 0 - j 0) ≤ n
  · rw [abs_mul]
    calc
      _ ≤ (2 / (n : ℝ)) * (A * level (x 0 - j 0)) :=
        mul_le_mul (cutoff_sub hn hw d j hxy) (h.delta _ _) (abs_nonneg _) (by positivity)
      _ = 2 * A * weight n (level (x 0 - j 0)) := by rw [weight_eq hn hd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono n (level_le_radius (x-j) 0))
        (by positivity)
  have hd' : n ≤ level (y 0 - j 0) := by
    have h₁ := level_triangle (x 0) (y 0) (j 0)
    have h₂ := coord_le hxy 0
    omega
  rw [cutoff_zero hn (le_of_not_ge hd), cutoff_zero hn hd', sub_self, zero_mul, abs_zero]
  exact mul_nonneg (by positivity) (weight_nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
