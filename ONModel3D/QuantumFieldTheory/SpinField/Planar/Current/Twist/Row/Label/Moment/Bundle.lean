module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Odd

/-! Counts of ordinary labelled legs. An occurrence removes exactly one
unit even when several occurrences are at the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open NonGaussian.Bridge Occupation Sector
open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I : Type} [DecidableEq I] {L U : List I} {x : I}

def bundle : List I → I → ℕ
  | [] => 0
  | y :: Y => unit y + bundle Y

theorem bundle_append (X Y : List I) : bundle (X++Y) = bundle X + bundle Y := by
  induction X with
  | nil => rw [List.nil_append,bundle,zero_add]
  | cons x X ih => rw [List.cons_append,bundle,bundle,ih,add_assoc]

theorem bundle_perm (h : L.Perm U) : bundle L = bundle U := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [bundle,bundle,ih]
  | swap => rw [bundle,bundle,bundle,bundle,add_left_comm]
  | trans _ _ h k => exact h.trans k

theorem bundle_pos (h : 0 < bundle L x) : x ∈ L := by
  induction L with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | cons y L ih =>
    by_cases he : x = y
    · exact List.mem_cons.mpr (.inl he)
    rw [bundle,Pi.add_apply,unit,Pi.single_eq_of_ne he,zero_add] at h
    exact List.mem_cons_of_mem _ (ih h)

theorem bundle_take (h : 0 < bundle L x) :
    ∃ R, L.Perm (x::R) ∧ bundle L - unit x = bundle R := by
  obtain ⟨R,S,rfl⟩ := List.append_of_mem (bundle_pos h)
  have hp : (R ++ x :: S).Perm (x :: (R++S)) := List.perm_middle
  refine ⟨_,hp,?_⟩
  rw [bundle_perm hp,bundle]
  exact funext fun _ => Nat.add_sub_cancel_left _ _

variable [Fintype I]

theorem bundle_sum (L : List I) : ∑ i, bundle L i = L.length := by
  induction L with
  | nil => simp [bundle]
  | cons x L ih =>
    simp only [bundle,Pi.add_apply,Finset.sum_add_distrib,sum_unit,ih,List.length_cons,add_comm]

theorem bundle_charge (L : List I) :
    monomial evaluation (bundle L) = Arm.labels L := by
  induction L with
  | nil => rw [bundle,monomial_zero,Arm.labels_nil]
  | cons x L ih => rw [bundle,monomial_mul,charge_unit,ih,Arm.labels_cons]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
