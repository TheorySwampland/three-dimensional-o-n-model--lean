module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph

/-! Evaluate an active chart program by the ordinary finite forest recursion with both seam entries retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Branch (Space J) ι} {a : J} {h : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots IsParent subtree)
open Network.Flow.Room (markSet)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)
    {s : Diagram.Shape} (r p : Diagram.Data s)
    (v : Diagram.Chain s → Atlas.Space) (z : Atlas.Space)
    (k : Diagram.Chain s → ℕ → Bool) (e : Diagram.Chain s → ℕ → ι)

local notation "P₀" => build b D C L H F r p v z k e
local notation "last" => Fintype.card (Diagram.Branch s)
local notation "a₀" => F.protect
local notation "b₀" => Subtype.val F.ratio

theorem stable (hf : Fit F) (n : ℕ) (i : Diagram.Branch s)
    (hi : (subtree a₀ b₀ p univ i).card ≤ n) :
    P₀ (n+1) i = P₀ n i := by
  have ha := one_lt_two.trans_le (Book.bound hf)
  induction n generalizing i with
  | zero =>
    have hi' : i ∈ subtree a₀ b₀ p univ i :=
      Diagram.Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hi'⟩)).elim
  | succ n ih =>
    cases i with
    | inl _ => rfl
    | inr i =>
      have hh : (∏ j ∈ children a₀ b₀ p univ (some (.inr i)), P₀ (n+1) j) =
          ∏ j ∈ children a₀ b₀ p univ (some (.inr i)), P₀ n j :=
        prod_congr rfl fun j hj => ih j (Nat.le_of_lt_succ
          ((Diagram.Forest.child_subtree_card_lt ha hf.ratio hj).trans_le hi))
      rw [build,build,hh]

theorem evaluates (hf : Fit F) (hi : Function.Injective (Tree.item p))
    (R : Item → Branch (Space J) ι → Branch (Space J) ι)
    (hl : ∀ i, R (Tree.item p (.inl i)) 1 = Branch.leaf (token J (p.1 i)))
    (hc : ∀ i x, R (Tree.item p (.inr i)) x =
      segment b D C L H z (v i) (r.2 i) F.ratio (k i) (e i) x (s.2.2 i+1)) :
    Tree.Evaluates a₀ b₀ R (Tree.items p) (program b D C L H F r p v z k e) := by
  refine Tree.build hi (v := P₀ last) ?_
  intro j
  rw [← stable b D C L H F r p v z k e hf last j (card_le_univ _)]
  cases j with
  | inl j =>
    rw [build,Network.Flow.Mark.Tree.merge,Diagram.Forest.no_child_leg
      (one_lt_two.trans_le (Book.bound hf)) hf.ratio,prod_empty,hl]
  | inr j =>
    rw [build,hc]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
