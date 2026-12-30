module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Part
import Mathlib.Tactic.Linarith

/-! A diagram with a single chain of marked spheres. Its branches are the
outer legs and one chain whose children are the inner legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram Below kids tree run)
open Diagram (Shape Data Branch Leg Chain first last size center Valid)

variable {s : Shape} {x : Data s} {A B Δ : ℝ} {κ : Type} [Fintype κ]
    {K : Kernel 2} {k : Kit κ}

/-- The magnetic variable of a leg in its own units. -/
def fieldAt (Δ : ℝ) (p : Point 2 × Spacing × Fin 2) : Mobius.Table :=
  p.2.1.val^Δ • MvPolynomial.X (p.2.2,p.1)

/-- Which legs of a single chain are enclosed by its first sphere. -/
def Enclosed (q : Sphere) (p : Point 2 × Spacing × Fin 2) : Prop :=
  radius (p.1 - q.1) < q.2.val ∧ p.2.1.val < q.2.val

theorem below_enclosed (B : ℝ) (x : Data s) (i : Leg s) (j : Chain s) :
    Below B x (.inl i) (.inr j) ↔ Enclosed (x.2 j) (x.1 i) := by
  change (radius ((x.1 i).1 - (x.2 j).1) < (x.2 j).2.val * B^0 ∧
    (x.1 i).2.1.val < (x.2 j).2.val * B^0) ↔ _
  rw [pow_zero,mul_one]
  rfl

theorem not_below_leg (hA : 1 < A) (hB : A^2 < B) (hx : Valid A B x) (i : Branch s) (j : Leg s) :
    ¬ Below B x i (.inl j) := by
  rw [Mobius.Table.below_iff hA hB hx]
  have h₁ := (Diagram.cover_radii hA hB x i).1.trans_lt (Diagram.cover_radii hA hB x i).2
  exact not_lt.mpr (add_nonneg (Mobius.radius_nonneg _) h₁.le)

theorem leg_tree (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) (i : Leg s)
    {n : ℕ} (hn : 0 < n) : tree K Δ k B x n (.inl i) = fieldAt Δ (x.1 i) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ _ => rfl

/-- With no chain all legs are roots. -/
theorem diagram_bare (h : Sound K Δ k A B) (hx : Valid A B x) (he : IsEmpty (Chain s)) :
    diagram K Δ k B x = Mobius.Table.value K (∏ i, fieldAt Δ (x.1 i)) := by
  classical
  have hr : kids B x none = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    simp only [kids,Finset.mem_filter,Finset.mem_univ,true_and]
    intro j
    cases j with
    | inl j => exact not_below_leg h.one_lt h.ratio hx i j
    | inr j => exact isEmptyElim j
  rw [diagram,hr,Fintype.prod_sum_type,Finset.prod_of_isEmpty (ι := Chain s),mul_one]
  refine congrArg (Mobius.Table.value K) (Finset.prod_congr rfl fun i _ => ?_)
  exact leg_tree _ _ _ _ _ i (Fintype.card_pos_iff.mpr ⟨.inl i⟩)

section

variable (h : Sound K Δ k A B) (hx : Valid A B x) (j : Chain s) (hj : ∀ i : Chain s, i = j)
include h hx hj

omit [Fintype κ] in
private theorem root_iff (i : Branch s) : (∀ l, ¬ Below B x i l) ↔ ¬ Below B x i (.inr j) := by
  refine ⟨fun hn => hn _,fun hn l => ?_⟩
  cases l with
  | inl l => exact not_below_leg h.one_lt h.ratio hx i l
  | inr l => rw [hj l]; exact hn

omit [Fintype κ] in
private theorem child_iff (i : Branch s) :
    (Below B x i (.inr j) ∧ ∀ l, Below B x i l → ¬ Below B x l (.inr j)) ↔
      Below B x i (.inr j) := by
  refine ⟨And.left,fun hi => ⟨hi,fun l hl => ?_⟩⟩
  cases l with
  | inl l => exact absurd hl (not_below_leg h.one_lt h.ratio hx i l)
  | inr l =>
    rw [hj l]
    exact fun hb => hb.2.not_ge (Mobius.Table.size_first_le h.large _ _)

open scoped Classical in
private theorem chain_tree :
    tree K Δ k B x (Fintype.card (Branch s)) (.inr j) =
      run K Δ k B (x.2 j).1 (x.2 j).2.val (s.2.2 j + 1)
        (∏ i, if Enclosed (x.2 j) (x.1 i) then fieldAt Δ (x.1 i) else 1) := by
  have hc : Fintype.card (Chain s) = 1 := Fintype.card_eq_one_iff.mpr ⟨j,hj⟩
  have hne : ¬ Below B x (.inr j) (.inr j) :=
    fun hb => hb.2.not_ge (Mobius.Table.size_first_le h.large _ _)
  rw [Fintype.card_sum,hc,tree,kids,Finset.prod_filter,Fintype.prod_sum_type]
  apply congrArg (run K Δ k B (x.2 j).1 (x.2 j).2.val (s.2.2 j + 1))
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)
    (fun i _ hi => absurd (hj i) hi)]
  simp only [child_iff h hx j hj]
  simp only [hne,ite_false,mul_one,below_enclosed]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [leg_tree K Δ k B x i (Fintype.card_pos_iff.mpr ⟨i⟩)]

open scoped Classical in
/-- The legs outside the sole chain multiply the result of applying all
its marks to the product of the inner legs. -/
theorem diagram_single :
    diagram K Δ k B x = Mobius.Table.value K
      ((∏ i, if Enclosed (x.2 j) (x.1 i) then 1 else fieldAt Δ (x.1 i)) *
        run K Δ k B (x.2 j).1 (x.2 j).2.val (s.2.2 j + 1)
          (∏ i, if Enclosed (x.2 j) (x.1 i) then fieldAt Δ (x.1 i) else 1)) := by
  have hne : ¬ Below B x (.inr j) (.inr j) :=
    fun hb => hb.2.not_ge (Mobius.Table.size_first_le h.large _ _)
  rw [diagram,kids,Finset.prod_filter,Fintype.prod_sum_type]
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)
    (fun i _ hi => absurd (hj i) hi)]
  simp only [root_iff h hx j hj,hne,not_false_eq_true,ite_true,below_enclosed,ite_not]
  rw [chain_tree h hx j hj]
  refine congrArg (Mobius.Table.value K) (congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_))
  rw [leg_tree K Δ k B x i (Fintype.card_pos_iff.mpr ⟨.inl i⟩)]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
