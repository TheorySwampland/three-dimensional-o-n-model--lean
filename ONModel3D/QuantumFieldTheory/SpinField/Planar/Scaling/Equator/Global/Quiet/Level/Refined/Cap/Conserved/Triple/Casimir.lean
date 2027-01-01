module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Action
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Compare the total Casimir to the entrywise Casimir. The shifted coupling has cubic minimal polynomial in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


def row : Space E ≃ₗ[ℝ] Angular.Row E where
  toFun w := (w 0,w 1,w 2)
  invFun v := WithLp.toLp 2 ![v.1,v.2.1,v.2.2]
  left_inv v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  right_inv v := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def L : Module.End ℝ (Space E) :=
  (row.symm.toLinearMap.comp A.L).comp row.toLinearMap

def M : Module.End ℝ (Space E) where
  toFun w := WithLp.toLp 2 fun i => A.C (w i)
  map_add' v w := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply,Angular.C,map_add]
    abel
  map_smul' c w := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply,RingHom.id_apply,Angular.C,map_smul,smul_neg,smul_sub]

def K : Module.End ℝ (Space E) := L A + LinearMap.id

theorem L_row (w : Space E) : row (L A w) = A.L (row w) := rfl

theorem M_row (w : Space E) : row (M A w) = A.M (row w) := rfl

theorem K_apply (w : Space E) : K A w = L A w + w := rfl

theorem M_apply (w : Space E) (i : Fin 3) : M A w i = A.C (w i) := rfl

theorem L_apply (w : Space E) (i : Fin 3) :
    L A w i = ![A.X (w 1) + A.Y (w 2),A.Z (w 2) - A.X (w 0),-A.Y (w 0) - A.Z (w 1)] i := rfl

theorem total (w : Space E) : (action A).C w = M A w + (2:ℝ) • K A w := by
  apply PiLp.ext
  intro i
  rw [casimir,K_apply]
  fin_cases i <;> norm_num [PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,
    generator_apply,M_apply,L_apply,Angular.C] <;> module

theorem cubic (w : Space E) : K A (K A (K A w)) = K A (K A w) + K A (M A w) := by
  apply row.injective
  simp only [K_apply,map_add,L_row,M_row]
  have h := A.cubic (row w)
  rw [two_smul] at h
  have he : A.L (A.L (A.L (row w))) = A.L (A.M (row w)) + A.M (row w) -
      A.L (row w) - (A.L (A.L (row w)) + A.L (A.L (row w))) := by
    rw [← h]
    abel
  rw [he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
