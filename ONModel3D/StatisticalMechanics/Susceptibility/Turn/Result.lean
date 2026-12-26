module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Cut
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Bound

/-! Near and far parts of the difference of the two rotation costs,
before the path estimate. Both the band and whole-torus versions are given. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube)
open Susceptibility.Torus (frame)
open Window (a c mask mass gradient level radius)

variable {N : ℕ+} {D : ℝ} (G : Torus.Data N D) (L : Side)
  {f : ZMod L.val → ℝ} {n : ℕ}

/-- Keep only the field-plane open paths in the shifted masks and a far
sum of squared correlations with first endpoint in the band. -/
theorem cut (hf : 0 ≤ f) (hn : 0 < n) (φ : ZMod L.val → ℝ) (H : Finset (Cube L)) {B : ℝ}
    (hφ : ∀ t, |φ (t+1) - φ t| ≤ B)
    (hH : ∀ x : Cube L, φ (x 0 + 1) ≠ φ (x 0) → x ∈ H ∧ x + Pi.single 0 1 ∈ H) :
    gap (frame G L) (fun x => f (x 0)) (gradient φ) ≤
      (∑ d, polar (frame G L) (fun x => f (x 0))
        (mask (a n) d φ) (mask (c n) d φ)) / mass L.val n +
      8 * G.β ^ 2 * B ^ 2 * ∑ x ∈ H, ∑ y : Cube L with n < level (y 2 - x 2),
        (frame G L).T (fun x => f (x 0)) x y ^ 2 :=
  (gap_le G L f φ hn).trans (add_le_add le_rfl
    (far_le G (fun x => hf (x 0)) hn φ H hφ hH))

theorem cut_radius (hf : 0 ≤ f) (hn : 0 < n) (φ : ZMod L.val → ℝ)
    (hφ : ∀ t, |φ (t+1) - φ t| ≤ 1) :
    gap (frame G L) (fun x => f (x 0)) (gradient φ) ≤
      (∑ d, polar (frame G L) (fun x => f (x 0))
        (mask (a n) d φ) (mask (c n) d φ)) / mass L.val n +
      8 * D ^ 2 * ∑ x, ∑ y, if n < radius (y-x) then
        (frame G L).T (fun x => f (x 0)) x y ^ 2 else 0 := by
  refine (cut G L hf hn φ Finset.univ hφ (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).trans
    (add_le_add le_rfl ?_)
  rw [one_pow, mul_one]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.pos.le G.upper 2)
    (by norm_num)) ?_ (by positivity) (by positivity)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : n < level (y 2 - x 2)
  · rw [ite_eq_left h, ite_eq_left (h.trans_le (Window.level_le_radius (y-x) 2))]
  rw [ite_eq_right h]
  exact ite_nonneg (sq_nonneg _) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
