module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Panel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! An axial conserved slice has spin one less after coupling its first free vector index, for every choice of the second component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


open Ward.Spin (sector mem_sector sector_X sector_Y)

def arm (s : ℝ) (u : E) (b : Fin 3) : Space E :=
  WithLp.toLp 2 fun a => panel A s u a b

variable {u : E} (he : A.C u = (s*(s+1)) • u) (hz : A.Z u = 0)

include he in
theorem entries (i j : Fin 3) :
    A.C (panel A s u i j) = (s*(s+1)) • panel A s u i j := by
  let W := sector A (s*(s+1))
  have hv : u ∈ W := (mem_sector A).mpr he
  have hx := sector_X A hv
  have hy := sector_Y A hv
  apply (mem_sector A).mp
  fin_cases i <;> fin_cases j
  · exact W.smul_mem _ hv
  · exact W.smul_mem _ hx
  · exact W.smul_mem _ hy
  · exact W.smul_mem _ hx
  · exact W.add_mem (sector_X A hx) (W.smul_mem _ hv)
  · exact sector_X A hy
  · exact W.smul_mem _ hy
  · exact sector_X A hy
  exact W.add_mem (sector_Y A hy) (W.smul_mem _ hv)

include he hz in
theorem arm_spin (j : Fin 3) :
    (action A).C (arm A s u j) = ((s-1)*((s-1)+1)) • arm A s u j := by
  have hm : M A (arm A s u j) = (s*(s+1)) • arm A s u j :=
    PiLp.ext fun i => entries A he i j
  have hl : L A (arm A s u j) = (-(s+1)) • arm A s u j := by
    apply row.injective
    rw [L_row,map_smul]
    exact panel_eigen A he hz j
  rw [total,K_apply,hm,hl]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
