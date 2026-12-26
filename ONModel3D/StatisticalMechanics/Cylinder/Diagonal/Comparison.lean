module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Double
import Mathlib.Tactic

/-! An even-width double cover bounds the diagonal heat trace by two ordinary torus partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable [Fintype P] [DecidableEq P]

theorem heat_le_double (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (hL : Even L.val) :
    (D L β x w ^ L.val).trace ≤ (T L β x w ^ (2*L.val)).trace := by
  rw [D_double, ← sumBox_zero]
  exact sumBox_le L β x w _ hL

theorem heat_le (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) (hL : Even L.val) :
    (D L β x w ^ L.val).trace ≤ (total (L := L) β x w (fun _ => 1))^2 := by
  rw [← trace_total]
  exact (heat_le_double L β x w hL).trans (even_double_le _ (T_transpose L β x w) hL)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
