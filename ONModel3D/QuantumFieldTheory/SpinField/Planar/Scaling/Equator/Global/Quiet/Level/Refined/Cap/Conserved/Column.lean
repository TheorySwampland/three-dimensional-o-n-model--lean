module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Keep the last spin indices along the axis. Only the first two
indices need to vary in order to compare rotations by the two currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open StressTensor.Unitarity
open StressTensor.Unitarity.Angular (Row e₀ e₁ e₂)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ} {v : E}

def panel (s : ℝ) (v : E) : Stress.Visible.Spin.Family E :=
  ![![ (s*(s-1)) • v, (s-1) • A.X v, (s-1) • A.Y v ],
    ![ (s-1) • A.X v, A.X (A.X v) + s • v, A.X (A.Y v) ],
    ![ (s-1) • A.Y v, A.X (A.Y v), A.Y (A.Y v) + s • v ]]

theorem panel_symmetric (i j : Fin 3) :
    panel A s v i j = panel A s v j i := by fin_cases i <;> fin_cases j <;> rfl

def column (s : ℝ) (v : E) (j : Fin 3) : Row E :=
  (panel A s v 0 j,panel A s v 1 j,panel A s v 2 j)

theorem panel_sum (hc : A.C v = (s*(s+1)) • v) (hz : A.Z v = 0) :
    A.X (A.X v) + A.Y (A.Y v) = -(s*(s+1)) • v := by
  rw [neg_smul,← hc,Angular.C,hz,map_zero,sub_zero]
  abel

theorem axial_first (hc : A.C v = (s*(s+1)) • v) (hz : A.Z v = 0) :
    A.L (column A s v 0) = (-(s+1)) • column A s v 0 := by
  have h₁ := A.ZX v
  rw [hz,map_zero,sub_zero] at h₁
  have h₂ : A.Z (A.Y v) = -A.X v := by rw [← A.YZ v,hz,map_zero,zero_sub,neg_neg]
  have hu := panel_sum A hc hz
  change A.L ((s*(s-1)) • v,(s-1) • A.X v,(s-1) • A.Y v) =
    (-(s+1)) • ((s*(s-1)) • v,(s-1) • A.X v,(s-1) • A.Y v)
  simp only [Angular.L_apply,map_smul,h₁,h₂,Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [← smul_add,hu]
    module
  · dsimp only
    module
  · dsimp only
    module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
