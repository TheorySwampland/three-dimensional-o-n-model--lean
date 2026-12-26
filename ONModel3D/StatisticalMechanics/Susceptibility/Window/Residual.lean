module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Support

/-! Pointwise cancellation of the centered potential on a step. The error
is charged only to visits in the band and within the time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold
open FixedCenter

variable {L : Side} {n : ℕ} {A : ℝ} {H : Finset (Cube L)}
  {φ w : ZMod L.val → ℝ} {x y : Cube L}

theorem residual_le (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (j : Cube L) (hxy : radius (x-y) ≤ 1) :
    |w (x 2 + d) * (φ (y 0) - φ (x 0)) -
      (potential n w d φ j y - potential n w d φ j x)| ≤
      2*A * weight n (radius (x-j)) + 2*A * weight n (radius (y-j)) := by
  have hA := h.nonneg
  have h₁ : |φ (y 0) - φ (x 0)| ≤ A := by
    rw [abs_sub_comm]
    apply (h.delta _ _).trans
    exact mul_le_of_le_one_right hA (by exact_mod_cast coord_le hxy 0)
  have he : w (x 2+d) * (φ (y 0) - φ (x 0)) -
      (potential n w d φ j y - potential n w d φ j x) =
      w (x 2+d) * (1 - a n (x 0 - j 0)) * (φ (y 0) - φ (x 0)) +
      (cutoff n w d j x - cutoff n w d j y) * (φ (y 0) - φ (j 0)) := by
    unfold potential cutoff
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (by
    rw [abs_mul, abs_sub_comm, ← abs_mul]
    exact cutoff_cost hn hw h d j (by rw [radius_sub_comm]; exact hxy))
  rw [abs_mul, abs_mul, a_deficit, mul_comm (2*A)]
  apply mul_le_mul _ _ (abs_nonneg _) (weight_nonneg _ _)
  · exact (mul_le_of_le_one_left (weight_nonneg _ _) (hw.size _)).trans
      (weight_mono n (level_le_radius (x-j) 0))
  exact h₁.trans (by linarith only [hA])

theorem target_radius (e : Cube L × Fin 3) :
    radius (e.1 - Large.target (project L) e) = 1 := by
  rw [radius_sub_comm, Large.target, add_sub_cancel_left, radius_step]

theorem potential_bound (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (j x : Cube L) :
    |potential n w d φ j x| ≤ if x ∈ region H n d then A * n else 0 := by
  split
  · exact potential_size hn hw h d j x
  rename_i hx
  have he : potential n w d φ j x = 0 := by
    by_contra hp
    exact hx (potential_support hn hw h hp (self_near x))
  rw [he, abs_zero]

theorem step_bound (hn : 0 < n) (hw : Profile n w) (h : Band n A H φ)
    (d : ZMod L.val) (j : Cube L) (e : Cube L × Fin 3) :
    |mask w d φ e -
      (potential n w d φ j (Large.target (project L) e) - potential n w d φ j e.1)| ≤
      (if e.1 ∈ region H n d then 2*A * weight n (radius (e.1-j)) else 0) +
      (if Large.target (project L) e ∈ region H n d then
        2*A * weight n (radius (Large.target (project L) e-j)) else 0) := by
  have hA := h.nonneg
  have h₀ (x : Cube L) : 0 ≤ if x ∈ region H n d then 2*A * weight n (radius (x-j)) else 0 :=
    ite_nonneg (mul_nonneg (by positivity) (weight_nonneg _ _)) le_rfl
  by_cases he : mask w d φ e -
      (potential n w d φ j (Large.target (project L) e) - potential n w d φ j e.1) = 0
  · rw [he, abs_zero]
    exact add_nonneg (h₀ _) (h₀ _)
  have hr := (target_radius e).le
  obtain ⟨hx,hy⟩ := residual_support hn hw h (j := j) (d := d) hr he
  rw [ite_eq_left hx, ite_eq_left hy]
  exact residual_le hn hw h d j hr

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
