module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Graph

/-! A physical graph with one terminal vertex carrying the entire
longitudinal field. The matrix uses both orientations of every edge,
including edges that become loops after identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal



variable {I E : Type} (G : Bridge.Graph I E) {f : I → ℝ}

def attach (hf : 0 ≤ f) : Bridge.Graph (Option I) (E ⊕ I) where
  left := Sum.elim (some ∘ G.left) some
  right := Sum.elim (some ∘ G.right) (fun _ => none)
  coupling := Sum.elim G.coupling f
  nonneg := Sum.rec G.nonneg hf

def vector (f : I → ℝ) (q : Trail.Radius I) (u : ℝ) (x : I) : SpinSpace 2 :=
  EuclideanSpace.single (0 : Fin 2) (f x * Real.sqrt (q.val x) * Real.sqrt u)

theorem vector_zero (f : I → ℝ) (q : Trail.Radius I) (u : ℝ) (x : I) :
    vector f q u x 1 = 0 := by
  exact Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) (f x * Real.sqrt (q.val x) * Real.sqrt u)

variable [Fintype I] [Fintype E] (hf : 0 ≤ f)

def partition (u : ℝ) : Trail.Weight I where
  toFun q := vacuum (attach G hf) (Source.table q.val u)
  continuous_toFun := (continuous_vacuum _).comp (continuous_pi fun i => by
    cases i
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_subtypeVal)

theorem partition_apply (u : ℝ) (q : Trail.Radius I) :
    partition G hf u q = vacuum (attach G hf) (Source.table q.val u) := rfl

theorem partition_pos (u : ℝ) (q : Trail.Radius I) : 0 < partition G hf u q :=
  vacuum_pos _ _

variable [DecidableEq I]

def matrix (q : Trail.Radius I) (x y : I) : ℝ :=
  2 * G.jump x y * Real.sqrt (q.val x) * Real.sqrt (q.val y)

omit [Fintype I] in
theorem matrix_symm (q : Trail.Radius I) (x y : I) : matrix G q x y = matrix G q y x := by
  rw [matrix,matrix,Prediction.jump_symm G x y]
  ring

omit [Fintype I] in
theorem matrix_nonneg (q : Trail.Radius I) (x y : I) : 0 ≤ matrix G q x y := by
  have := G.jump_nonneg x y
  unfold matrix
  positivity

theorem attach_jump (x y : I) :
    (attach G hf).jump (some x) (some y) = G.jump x y := by
  rw [Prediction.jump_sum, Prediction.jump_sum, Fintype.sum_sum_type]
  simp [attach]

theorem attach_last (x : I) :
    (attach G hf).jump (some x) none = f x / 2 := by
  rw [Prediction.jump_sum, Fintype.sum_sum_type]
  simp [attach]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end
