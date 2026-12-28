module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Comparison

/-! The colour comparison for the homogeneous terms of an exponential
expansion. The sites of sources and interactions are independent
finite lists, and the real labels on the interaction list are summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset

variable {I J V : Type}

def marking (d : I → Fin 2) : I ⊕ J → Option (Fin 2) :=
  Sum.elim (some ∘ d) (fun _ => none)

def Allowed (d : I → Fin 2) (p q : I → V) (u v : J → V) (f : J → Fin 2)
    [Fintype I] [Fintype J] : Prop :=
  Valid (marking d) (Sum.elim p u) (Sum.elim q v) (Sum.elim d f) univ

variable [Fintype I] [Fintype J]

def source (m : Bool) (d : I → Fin 2) (p q : I → V) : Obs V :=
  ∏ i, pair m (if m then 0 else d i) (p i) (q i)

def chain (m : Bool) (u v : J → V) (f : J → Fin 2) : Obs V :=
  ∏ j, pair m (f j) (u j) (v j)

variable [Fintype V]

open Classical in
def weighted (m : Bool) (d : I → Fin 2) (p q : I → V) (u v : J → V)
    (f : J → Fin 2) :=
  if m = true ∨ Allowed d p q u v f then mean (source m d p q * chain m u v f) else 0

private theorem slots (m : Bool) (d : I → Fin 2) (p q : I → V) (u v : J → V)
    (f : I ⊕ J → Fin 2) :
    term m (marking d) (Sum.elim p u) (Sum.elim q v) univ f =
      weighted m d p q u v (f ∘ Sum.inr) := by
  classical
  have he : paint false (marking d) f = Sum.elim d (f ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  have hd : diagram m (Sum.elim p u) (Sum.elim q v) (paint m (marking d) f) univ =
      source m d p q * chain m u v (f ∘ Sum.inr) := by
    rw [diagram, Fintype.prod_sum_type]
    rfl
  cases m
  · simp only [term, read, hd]
    simp only [weighted, he, Allowed]
    congr 1
  · simp [weighted, read, hd]

variable [DecidableEq I] [DecidableEq J]

private theorem split_total (m : Bool) (d : I → Fin 2) (p q : I → V) (u v : J → V) :
    total m (marking d) (Sum.elim p u) (Sum.elim q v) univ =
      (Fintype.card (I → Fin 2) : ℝ) * ∑ f, weighted m d p q u v f := by
  let H (w : (I → Fin 2) × (J → Fin 2)) := weighted m d p q u v w.2
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J (Fin 2)) _ H
    (fun f => slots m d p q u v f)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [H, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem uniform_compare (d : I → Fin 2) (p q : I → V) (u v : J → V) :
    (∑ f, weighted false d p q u v f) ≤ ∑ f, weighted true d p q u v f := by
  classical
  have h := compare (marking d) (Sum.elim p u) (Sum.elim q v) univ
  rw [split_total, split_total] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos)

omit [DecidableEq I] in
theorem total_chain (d : I → Fin 2) (p q : I → V) (u v : J → V) :
    (∑ f, weighted true d p q u v f) =
      ∑ f : J → Fin 2, mean (source true d p q * chain false u v f) := by
  have he (m : Bool) : (∑ f : J → Fin 2, chain m u v f) =
      ∏ j, ∑ c, pair m c (u j) (v j) :=
    (Fintype.prod_sum (fun j c => pair m c (u j) (v j))).symm
  simp only [weighted, true_or, ite_true, ← map_sum, ← Finset.mul_sum, he, pair_sum_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
