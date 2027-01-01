module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Casimir
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Casimir
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The entrywise and total spin problems are inverse to one another after reversing the sign of the shifted coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


open Ward.Spin (cycle cycle_C)

structure Adjacent (S T J : Module.End ℝ E) : Prop where
  diff : ∀ x, T x = S x + (2:ℝ) • J x
  commute : ∀ x, S (J x) = J (S x)
  cubic : ∀ x, J (J (J x)) = J (J x) + J (S x)

theorem Adjacent.rev {S T J : Module.End ℝ E} (h : Adjacent S T J) : Adjacent T S (-J) := by
  constructor
  · intro x
    rw [h.diff,LinearMap.neg_apply]
    module
  · intro x
    rw [LinearMap.neg_apply,map_neg,h.diff,h.commute,LinearMap.neg_apply,h.diff,map_add,map_smul]
  intro x
  simp only [LinearMap.neg_apply,map_neg,h.cubic,h.diff,map_add,map_smul]
  module

theorem commute (w : Space E) : M A (K A w) = K A (M A w) := by
  have hx (x : E) := Conserved.casimir_X A x
  have hy (x : E) : A.C (A.Y x) = A.Y (A.C x) := by
    have h := Conserved.casimir_X (cycle A) x
    rw [cycle_C,cycle_C] at h
    exact h
  have hz (x : E) : A.C (A.Z x) = A.Z (A.C x) := by
    have h := Conserved.casimir_X (cycle (cycle A)) x
    rw [cycle_C,cycle_C,cycle_C,cycle_C] at h
    exact h
  have hadd (x y : E) : A.C (x+y) = A.C x + A.C y := map_add (Ward.Spin.casimir A) x y
  have hsub (x y : E) : A.C (x-y) = A.C x - A.C y := map_sub (Ward.Spin.casimir A) x y
  have hneg (x : E) : A.C (-x) = -A.C x := map_neg (Ward.Spin.casimir A) x
  rw [K_apply,K_apply,map_add]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [M_apply,L_apply,hx,hy,hz,hadd,hsub,hneg]

theorem adjacent : Adjacent (M A) (Ward.Spin.casimir (action A)) (K A) :=
  ⟨total A,commute A,cubic A⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
