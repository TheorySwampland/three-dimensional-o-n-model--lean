module

public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Angle
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Mask

/-! The two-hat cut of slice and gap (7). Discard only the nonnegative
far current of the plane containing the field axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn

open PhaseDiagram.Threshold (Side Cube)
open Susceptibility.Torus (frame)
open Window (a c mask mass gradient)

variable {N : ℕ+} {D : ℝ} {n : ℕ}
  (G : Torus.Data N D) (L : Side) (f φ : ZMod L.val → ℝ)

/-- Gradient identity on the periodic graph. -/
theorem gap_gradient (F : Cube L → ℝ) :
    gap (frame G L) F (gradient φ) =
      (1 / 2 : ℝ) * ∑ x, ∑ y,
        F x * F y * (frame G L).T F x y * (φ (x 0) - φ (y 0)) ^ 2 :=
  gap_grad (frame G L) F (fun x => φ (x 0))

/-- The near part is kept as a polarized difference, ready for the estimate
on individual open paths. -/
theorem gap_le (hn : 0 < n) :
    gap (frame G L) (fun x => f (x 0)) (gradient φ) ≤
      (∑ d, polar (frame G L) (fun x => f (x 0))
        (mask (a n) d φ) (mask (c n) d φ)) / mass L.val n +
      far (frame G L) (fun x => f (x 0)) G.k G.j φ n := by
  rw [polar_mask φ _ _ hn]
  change _ ≤ _ + far (frame G L) (fun x => f (x 0)) G.i G.j φ n -
    far (frame G L) (fun x => f (x 0)) G.k G.j φ n + _
  rw [sub_add_cancel]
  exact le_add_of_nonneg_right (far_nonneg G.i G.j φ G f hn)

/-- Per-site version of the cut. The shift average needs no invariance of
the individual paths. -/
theorem gap_le_normalized (hn : 0 < n) :
    gap (frame G L) (fun x => f (x 0)) (gradient φ) / (Fintype.card (Cube L) : ℝ) ≤
      (∑ d, polar (frame G L) (fun x => f (x 0))
        (mask (a n) d φ) (mask (c n) d φ)) / (mass L.val n * Fintype.card (Cube L)) +
      far (frame G L) (fun x => f (x 0)) G.k G.j φ n / Fintype.card (Cube L) := by
  rw [div_mul_eq_div_div, ← add_div]
  exact div_le_div_of_nonneg_right (gap_le G L f φ hn) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Turn
end
