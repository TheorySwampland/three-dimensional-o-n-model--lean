module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Column
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The transverse columns obey the same first-descendant equality
as the axial column. This follows from the three commutators alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open StressTensor.Unitarity
open StressTensor.Unitarity.Angular (Row e₀ e₁ e₂)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ} {v : E}

theorem panel_eigen (hc : A.C v = (s*(s+1)) • v) (hz : A.Z v = 0) (i : Fin 3) :
    A.L (column A s v i) = (-(s+1)) • column A s v i := by
  have hx : A.Z (A.X v) = A.Y v := by simpa only [hz,map_zero,sub_zero] using A.ZX v
  have hy : A.Z (A.Y v) = -A.X v := by rw [← A.YZ v,hz,map_zero,zero_sub,neg_neg]
  have hxy : A.Y (A.X v) = A.X (A.Y v) := (sub_eq_zero.mp ((A.XY v).trans hz)).symm
  have hxx : A.Z (A.X (A.X v)) = (2:ℝ) • A.X (A.Y v) := by
    rw [sub_eq_iff_eq_add.mp (A.ZX (A.X v)),hx,hxy,two_smul]
  have hyy : A.Z (A.Y (A.Y v)) = -(2:ℝ) • A.X (A.Y v) := by
    rw [← sub_sub_cancel (A.Y (A.Z (A.Y v))) (A.Z (A.Y (A.Y v))),A.YZ,hy,map_neg,
      hxy,neg_smul,two_smul]
    abel
  have hz' : A.Z (A.X (A.Y v)) = A.Y (A.Y v) - A.X (A.X v) := by
    rw [sub_eq_iff_eq_add.mp (A.ZX (A.Y v)),hy,map_neg,sub_eq_add_neg]
  have hu := panel_sum A hc hz
  have hu' : A.Y (A.Y v) = -(s*(s+1)) • v - A.X (A.X v) := by rw [← hu]; abel
  have hx' : A.Y (A.X (A.Y v)) = A.X (A.Y (A.Y v)) + A.X v := by
    rw [← sub_sub_cancel (A.X (A.Y (A.Y v))) (A.Y (A.X (A.Y v))),A.XY,hy,sub_neg_eq_add]
  have hy' : A.X (A.X (A.Y v)) = A.Y (A.X (A.X v)) + A.Y v := by
    rw [← hxy,sub_eq_iff_eq_add.mp (A.XY (A.X v)),hx,add_comm]
  fin_cases i
  · exact axial_first A hc hz
  · change A.L ((s-1) • A.X v,A.X (A.X v) + s • v,A.X (A.Y v)) =
      (-(s+1)) • ((s-1) • A.X v,A.X (A.X v) + s • v,A.X (A.Y v))
    rw [Angular.L_apply,Prod.smul_mk,Prod.smul_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [map_add,hx',map_smul,hu',map_sub,map_smul]
      module
    · rw [hz',hu',map_smul]
      module
    · rw [map_smul,hxy,map_add,hxx,map_smul,hz,smul_zero]
      module
  change A.L ((s-1) • A.Y v,A.X (A.Y v),A.Y (A.Y v) + s • v) =
    (-(s+1)) • ((s-1) • A.Y v,A.X (A.Y v),A.Y (A.Y v) + s • v)
  rw [Angular.L_apply,Prod.smul_mk,Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [map_add,hy',map_smul,hu',map_sub,map_smul]
    module
  · rw [map_add,hyy,map_smul,hz,smul_zero,map_smul]
    module
  · rw [map_smul,hz',hu']
    module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
