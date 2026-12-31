module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Root

/-! Sum the attachments to all retained sites at once. At each step
test one eligible object. Keeping it opens its neighbors and deleting
it leaves the root set unchanged. Each subset is counted just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset
open scoped Classical

open Real (exp)

namespace Letter

variable {I : Type} {R S V : Finset I} {E : I → Finset I}
    {w p : I → ℝ} {i : I}

/-- Every nonempty part has an incoming edge or contains a root. -/
def Attached (E : I → Finset I) (R V : Finset I) : Prop :=
  ∀ U ⊆ V, U.Nonempty → ∃ x ∈ U, x ∈ R ∨ ∃ y ∈ V, y ∉ U ∧ x ∈ E y

theorem Attached.rest (h : Attached E R (insert i V)) : Attached E (R ∪ E i) V := by
  intro U hu hn
  obtain ⟨x,hx,h⟩ := h U (hu.trans (subset_insert _ _)) hn
  refine ⟨x,hx,?_⟩
  rcases h with h|⟨y,hy,ht,he⟩
  · exact Or.inl (mem_union_left _ h)
  rcases mem_insert.mp hy with rfl|hy
  · exact Or.inl (mem_union_right _ he)
  exact Or.inr ⟨y,hy,ht,he⟩

def attached (E : I → Finset I) (w : I → ℝ) (R S : Finset I) :=
  ∑ V ∈ S.powerset with Attached E R V, ∏ x ∈ V, w x

theorem attached_step (E : I → Finset I) (R : Finset I) (hi : i ∉ S)
    (hw : ∀ x, 0 ≤ w x) :
    attached E w R (insert i S) ≤ attached E w R S + w i * attached E w (R ∪ E i) S := by
  rw [attached,sum_filter,sum_powerset_insert hi,attached,sum_filter,attached,sum_filter,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun V hv => ?_)
  by_cases h : Attached E R (insert i V)
  · rw [ite_eq_left h,ite_eq_left h.rest,prod_insert (notMem_mono (mem_powerset.mp hv) hi)]
  rw [ite_eq_right h]
  exact mul_nonneg (hw _) (by split; exact prod_nonneg (fun x _ => hw x); exact le_rfl)

theorem attached_empty (E : I → Finset I) (w : I → ℝ) (h : Disjoint S R) :
    attached E w R S = 1 := by
  have he : S.powerset.filter (Attached E R) = {∅} := by
    ext V
    rw [mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨hv,ha⟩
      by_contra hn
      obtain ⟨x,hx,hx'|⟨y,hy,hy',_⟩⟩ := ha V Subset.rfl (ne_empty_iff_nonempty.mp hn)
      · exact disjoint_left.mp h (hv hx) hx'
      exact hy' hy
    rintro rfl
    refine ⟨empty_subset _,?_⟩
    rintro U hu ⟨x,hx⟩
    exact (notMem_empty x (hu hx)).elim
  simp [attached,he]

theorem attached_bound (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x ∈ S, w x * exp (∑ y ∈ E x, p y) ≤ p x) (R : Finset I) :
    attached E w R S ≤ exp (∑ i ∈ S ∩ R, p i) := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases hd : Disjoint S R
    · rw [attached_empty E w hd,disjoint_iff_inter_eq_empty.mp hd,sum_empty,Real.exp_zero]
    obtain ⟨i,hi,hr⟩ := not_disjoint_iff.mp hd
    let T := S.erase i
    have ht : T ⊆ S := erase_subset _ _
    have hu : i ∉ T := notMem_erase _ _
    have he : S = insert i T := (insert_erase hi).symm
    have hx : S ∩ R = insert i (T ∩ R) := by rw [he,insert_inter_of_mem hr]
    have hu' := ih T (erase_ssubset hi) (fun j hj => h j (ht hj))
    have hc : (∑ j ∈ T ∩ (R ∪ E i), p j) ≤ (∑ j ∈ T ∩ R, p j) + ∑ j ∈ E i, p j := by
      have hs : T ∩ (R ∪ E i) ⊆ (T ∩ R) ∪ E i := by
        intro j hj
        obtain ⟨h₀,h₁⟩ := mem_inter.mp hj
        rcases mem_union.mp h₁ with h₁|h₁
        · exact mem_union_left _ (mem_inter.mpr ⟨h₀,h₁⟩)
        exact mem_union_right _ h₁
      refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hp x)).trans ?_
      exact (le_add_of_nonneg_right (sum_nonneg fun x _ => hp x)).trans_eq
        (sum_union_inter (s₁ := T ∩ R) (s₂ := E i) (f := p))
    have hf := (hu' (R ∪ E i)).trans (Real.exp_le_exp.mpr hc)
    rw [Real.exp_add] at hf
    rw [hx,he,sum_insert (fun hi' => hu (mem_inter.mp hi').1),Real.exp_add]
    refine (attached_step E R hu hw).trans ((add_le_add (hu' R)
      (mul_le_mul_of_nonneg_left hf (hw i))).trans ?_)
    rw [mul_comm (exp (∑ j ∈ T ∩ R, p j)) (exp _),← mul_assoc,← one_add_mul]
    have ha : 1 + p i ≤ exp (p i) := (add_comm _ _).trans_le (Real.add_one_le_exp _)
    exact mul_le_mul_of_nonneg_right
      ((add_le_add le_rfl (h i hi)).trans ha) (Real.exp_pos _).le

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
