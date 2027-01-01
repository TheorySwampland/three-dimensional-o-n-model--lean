module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fusion

/-! Read the packed head jointly with ordinary tail slots using one assignment to the disjoint sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Finset
open scoped Classical


open StatisticalMechanics (move)
variable {k l : ℕ} {D E : Finset Site} {y : Site} {A : Type}

def sizes (l : ℕ) : Fin (k+1) → ℕ := Fin.cases l (fun _ => 1)

def fan (k l : ℕ) : (Σ i : Fin (k+1), Fin (sizes l i)) ≃ (Fin l ⊕ Fin k) where
  toFun z := Fin.cases (motive := fun i => Fin (sizes l i) → Fin l ⊕ Fin k)
    Sum.inl (fun i _ => Sum.inr i) z.1 z.2
  invFun := Sum.elim (fun i => ⟨0,i⟩) (fun i => ⟨i.succ,(0 : Fin 1)⟩)
  left_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have he : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst j
      rfl
  right_inv := by rintro (i|i) <;> rfl

def order (h : Disjoint E (StatisticalMechanics.move y D)) (u : Fin k ≃ ↥E) :
    (Σ i : Fin (k+1), Fin (sizes D.card i)) ≃ Fin (E ∪ StatisticalMechanics.move y D).card :=
  (fan k D.card).trans ((Equiv.sumCongr D.equivFin.symm u).trans
    ((parts h).trans (E ∪ StatisticalMechanics.move y D).equivFin))

def loc (h : Disjoint E (StatisticalMechanics.move y D)) (u : Fin k ≃ ↥E)
    (i : Fin (k+1)) (j : Fin (sizes D.card i)) :=
  (E ∪ StatisticalMechanics.move y D).equivFin.symm (order h u ⟨i,j⟩)

theorem loc_zero (h : Disjoint E (StatisticalMechanics.move y D)) (u : Fin k ≃ ↥E) (j : Fin D.card) :
    loc h u 0 j = parts h (.inl (D.equivFin.symm j)) :=
  (E ∪ StatisticalMechanics.move y D).equivFin.symm_apply_apply _

theorem loc_succ (h : Disjoint E (StatisticalMechanics.move y D)) (u : Fin k ≃ ↥E) (i : Fin k) (j : Fin 1) :
    loc h u i.succ j = parts h (.inr (u i)) :=
  (E ∪ StatisticalMechanics.move y D).equivFin.symm_apply_apply _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
