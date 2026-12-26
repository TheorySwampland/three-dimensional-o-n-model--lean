module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Half
import Mathlib.Tactic

/-! The unnormalized positive diagonal heat trace is read on a ring with one transverse translation at its seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

def halfKernel (β : ℝ) (s t : Layer N L) : ℝ :=
  Real.exp (β * ((rung id s + rung id t) / 2 + bridge id s t))

def skew (L : ℕ+) (β : ℝ) (p : ℕ) [NeZero (2*p)] (σ : Fin (2*p) → Layer N L) : ℝ :=
  ∏ j, halfKernel β (σ j)
    (if j.val + 1 = 2*p then slide (p : ZMod L.val) (σ (j+1)) else σ (j+1))

theorem continuous_halfKernel (N L : ℕ+) (β : ℝ) :
    Continuous (fun z : Layer N L × Layer N L => halfKernel β z.1 z.2) := by
  unfold halfKernel rung bridge
  fun_prop

theorem continuous_skew (N L : ℕ+) (β : ℝ) (p : ℕ) [NeZero (2*p)] :
    Continuous (skew (N := N) L β p) := by
  unfold skew
  refine continuous_finsetProd _ fun j _ => ?_
  unfold halfKernel rung bridge slide
  by_cases h : j.val + 1 = 2*p <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem Q_eq (β : ℝ) (x : P → Spin N) (w : P → ℝ) (s t : Row P L) :
    Q L β x w s t = (weight w s * weight w t) * halfKernel β (x ∘ s) (x ∘ t) := rfl

theorem D_power [Fintype P] [DecidableEq P] (L : ℕ+) (β : ℝ) (x : P → Spin N)
    (w : P → ℝ) (p : ℕ) : D L β x w ^ p =
      Q L β x w ^ (2*p) * shift P (L := L) (-↑p) := by
  rw [Q_even, shift_pow, mul_assoc, shift_add, add_neg_cancel, shift_zero, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
