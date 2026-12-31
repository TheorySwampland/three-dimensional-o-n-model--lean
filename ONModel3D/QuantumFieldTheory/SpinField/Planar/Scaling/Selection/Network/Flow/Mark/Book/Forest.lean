module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Packet

/-! Match the recursive program and the polynomial recursion. The same subtree cardinal bounds the depth of both evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Critical.Interaction (Kernel)
open Mobius.Table (Kit tree kids kids_eq)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry (Guard Inside scale Margin)
open Finset
open Diagram.Forest (children subtree)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {Δ ε : ℝ} {k : Kit κ}
    {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)} {K : Kernel 2}
    {s : Diagram.Shape} {x : Diagram.Data s}
    (m : Margin ε b.inner b.outer) (ha : Fit F) (hx : Diagram.Valid F.protect F.ratio.val x)

include m ha hx

theorem guard_children (i : Diagram.Chain s) :
    Guard F.ratio.val ε x
      (Cut.Scheme.merge (children F.protect F.ratio.val x univ (some (.inr i)))
        ((b.scheme s).branch F.protect F.ratio.val x))
      (Inside F.ratio.val ε x (x.2 i).1 (scale F.ratio.val x i 0 / 2)) := by
  have hA := one_lt_two.trans_le (bound ha)
  refine Geometry.merge hx hA ha.ratio m.positive.le
    (fun j _ => m.branch b.base hx (bound ha) ha.ratio b.small j) ?_
  intro j hj _ hu
  refine Geometry.Inside.place hu (le_trans ?_ (div_le_div_of_nonneg_left
    (Diagram.positive F.ratio.property x (Diagram.first (.inr i))).le two_pos (bound ha)))
  exact (add_le_add_right (le_mul_of_one_le_left
    (Diagram.positive F.ratio.property x (Diagram.last j)).le hA.le) _).trans
      (Diagram.Forest.child_margin hA ha.ratio hj).le

theorem encode_branch (he : F.ends = b.ends) (hf : F.Prints Δ k)
    (hd : ∀ i j, k.entry i j = entry D i j) (h : Agrees L K Δ) (hs : Similar L)
    (n : ℕ) (i : Diagram.Branch s) (hi : (subtree F.protect F.ratio.val x univ i).card ≤ n) :
    encode Δ (Source.value L (token ℝ ∘ b.labels F.ratio x) (key D)
      ((b.scheme s).branch F.protect F.ratio.val x i)) = tree K Δ k F.ratio.val x n i := by
  have hA := one_lt_two.trans_le (bound ha)
  induction n generalizing i with
  | zero =>
    have hm : i ∈ subtree F.protect F.ratio.val x univ i :=
      Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hm⟩)).elim
  | succ n ih =>
    rw [congrFun ((b.scheme s).branch_eq hA ha.ratio x) i]
    cases i with
    | inl i =>
      rw [Cut.Scheme.step,Source.word,Multiset.map_singleton,Multiset.prod_singleton,
        Function.comp_apply,encode_token,tree]
      rfl
    | inr i =>
      rw [Cut.Scheme.step,encode_packet m i (guard_children m ha hx i) he hf hd h hs _ le_rfl,
        Source.merge,map_prod,tree,kids_eq hA ha.ratio hx]
      refine congrArg (Mobius.Table.run K Δ k F.ratio.val (x.2 i).1 (x.2 i).2.val _) ?_
      exact prod_congr rfl fun j hj =>
        ih j (Nat.le_of_lt_succ ((Diagram.Forest.child_subtree_card_lt hA ha.ratio hj).trans_le hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
