module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold.Boundary

/-! The folded graph is enlarged back to the full graph before using
the real transverse kernel. Its pinning fields survive only as weights
on the two endpoints of the kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold

open StatisticalMechanics PhaseDiagram XY Susceptibility
open Stiffness.Slab (kernel)
open Imaginary (total)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {G : NonGaussian.Bridge.Graph V E} {s : V → Option Bool} {b : E → ℝ} {φ : V → ℝ}

theorem screen (h : Compatible G s b φ) (hu : ∀ e, G.left e ≠ G.right e)
    {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    Real.log (total G.charge G.coupling b 1 / XY.partition G.charge G.coupling 1) ≤
      2 * loss G s + (∑ x, ∑ y, (w x + field G s x) * (w y + field G s y) *
        kernel (N := 2) 0 1 G.left G.right G.coupling w x y *
          (Real.cosh (φ x - φ y) - 1)) / 2 := by
  refine (log_ratio_le h).trans (add_le_add le_rfl ?_)
  have hl := Ray.tilt_mono G.left G.right (fun e => (active_bounds G s e).1)
    (fun e => (active_bounds G s e).2) (field_nonneg G s)
    (fun x => le_add_of_nonneg_left (hw x)) (Leg.gradient G.left G.right φ)
  exact (Real.log_le_log (tilt_pos G s φ) hl).trans
    (gradient_screen_of_le hu G.nonneg hw (fun x => le_add_of_nonneg_right (field_nonneg G s x)) φ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold
