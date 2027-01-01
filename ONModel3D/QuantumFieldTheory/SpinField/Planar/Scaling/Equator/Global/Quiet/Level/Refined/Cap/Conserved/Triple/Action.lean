module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Give a triple of vectors its Hilbert norm and rotate the vector index together with the original representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


abbrev Space (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin 3 => E)

def generator (J : Module.End ℝ E) (i j : Fin 3) : Module.End ℝ (Space E) where
  toFun w := WithLp.toLp 2 fun k => J (w k) +
    (if k = j then w i else 0) - (if k = i then w j else 0)
  map_add' u v := by
    apply PiLp.ext
    intro k
    simp only [PiLp.add_apply,map_add]
    split_ifs <;> abel
  map_smul' c u := by
    apply PiLp.ext
    intro k
    simp only [PiLp.smul_apply,RingHom.id_apply,map_smul,smul_sub,smul_add]
    split_ifs <;> simp

theorem generator_apply (J : Module.End ℝ E) (i j : Fin 3) (u : Space E) (k : Fin 3) :
    generator J i j u k = J (u k) + (if k = j then u i else 0) - (if k = i then u j else 0) :=
  rfl

theorem skew (J : Module.End ℝ E) (h : ∀ u v, ⟪J u,v⟫ = -⟪u,J v⟫)
    (i j : Fin 3) (u v : Space E) :
    ⟪generator J i j u,v⟫ = -⟪u,generator J i j v⟫ := by
  have hl (k l : Fin 3) (x y : E) : ⟪if k = l then x else 0,y⟫ =
      if k = l then ⟪x,y⟫ else 0 := by split <;> simp
  have hr (k l : Fin 3) (x y : E) : ⟪x,if k = l then y else 0⟫ =
      if k = l then ⟪x,y⟫ else 0 := by split <;> simp
  simp only [PiLp.inner_apply,generator_apply,inner_sub_left,inner_add_left,
    inner_sub_right,inner_add_right,h,hl,hr,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Finset.sum_neg_distrib]
  ring

def action : Angular (Space E) where
  X := generator A.X 0 1
  Y := generator A.Y 0 2
  Z := generator A.Z 1 2
  XY w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [PiLp.sub_apply,generator_apply,← A.XY] <;> abel
  YZ w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [PiLp.sub_apply,generator_apply,← A.YZ] <;> abel
  ZX w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [PiLp.sub_apply,generator_apply,← A.ZX] <;> abel
  skewX := skew _ A.skewX _ _
  skewY := skew _ A.skewY _ _
  skewZ := skew _ A.skewZ _ _

theorem casimir (w : Space E) :
    (action A).C w = -(generator A.X 0 1 (generator A.X 0 1 w)) -
      generator A.Y 0 2 (generator A.Y 0 2 w) - generator A.Z 1 2 (generator A.Z 1 2 w) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
