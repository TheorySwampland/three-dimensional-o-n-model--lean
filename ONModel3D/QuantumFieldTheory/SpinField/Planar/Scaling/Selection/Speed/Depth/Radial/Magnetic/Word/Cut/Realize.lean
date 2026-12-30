module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scheme
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Branch

/-! Every lattice erasure and every physical translation is reproduced
by the signed expansion. No approximation is used when moving between
the tree and the ordinary words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Filter Network Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    {α β : Type} {f : α → Observable} {N : β → ℝ}

namespace Lattice

include hν in
theorem advance {o : Site} {W : ℕ → Wall α β κ} {r : ℕ}
    (hf : ∀ i, IsBoundedObservable (f i)) (hB : 1 ≤ B)
    (P : Program α β) (X : Test r)
    (hp : ∀ σ, live ν f N P σ = X.val (StatisticalMechanics.shift o σ))
    (n : ℕ) (h : ∀ j < n, Fits e (F (B^j*r)) (G (B^j*r)) ν f N o (W j))
    (σ : SpinConfiguration 2) :
    live ν f N (Wall.packet W P n) σ =
      (Word.Wall.advance e F G (ν := ν) hB X n).val (StatisticalMechanics.shift o σ) := by
  induction n generalizing σ with
  | zero =>
    rw [Wall.packet,Word.Wall.advance]
    exact hp σ
  | succ n ih =>
    rw [Wall.packet,Word.Wall.advance]
    exact Fits.erase e _ _ (h n (Nat.lt_succ_self _)) hν hf _ _
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) σ

structure Realizes (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s)
    (f : α → Observable) (N : β → ℝ) (S : Scheme s α β κ) : Prop where
  bounded : ∀ i, IsBoundedObservable (f i)
  leg : ∀ i σ, f (S.leg i) σ = (Tree.leg hν R T (x.1 i).2.1 (x.1 i).2.2).val
    (StatisticalMechanics.shift (Tree.anchor T x (.inl i)) σ)
  wall : ∀ i, ∀ j < s.2.2 i + 1,
    let r := B^j * Tree.entry R T B x (.inr i)
    Fits e (F r) (G r) ν f N (Tree.anchor T x (.inr i)) (S.wall i j)

variable {S : Scheme s α β κ} (h : Tree.Fits R T A B x)
    (hr : Realizes hν e F G R T B x f N S)

include hr in
theorem branch (i : Branch s) (σ : SpinConfiguration 2) :
    live ν f N (S.branch A B x i) σ =
      (Tree.result hν e F G h i).val (StatisticalMechanics.shift (Tree.anchor T x i) σ) := by
  suffices he : ∀ n, ∀ i : Branch s, (Forest.subtree A B x univ i).card ≤ n →
      ∀ τ, live ν f N (S.branch A B x i) τ =
        (Tree.result hν e F G h i).val (StatisticalMechanics.shift (Tree.anchor T x i) τ) from
    he _ i le_rfl σ
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : j ∈ Forest.subtree A B x univ j :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hj (card_pos.mpr ⟨j,hj'⟩)).elim
  | succ n ih =>
    intro j hj τ
    rw [S.branch_eq h.outer h.finer x]
    cases j with
    | inl j =>
      rw [Scheme.step,live,Program.value_word,Tree.result_leg,
        Multiset.map_singleton,Multiset.prod_singleton]
      exact hr.leg j τ
    | inr j =>
      let o := Tree.anchor T x (.inr j)
      let P := Scheme.merge (Tree.kids A B x (.inr j)) (S.branch A B x)
      let X := Tree.merge h (.inr j) (Tree.result hν e F G h)
      have hp (ζ) : live ν f N P ζ = X.val (StatisticalMechanics.shift o ζ) := by
        unfold P
        rw [live,Scheme.value_merge]
        refine prod_congr rfl fun k hk => ?_
        have hk' := (Forest.child_subtree_card_lt h.outer h.finer hk).trans_le hj
        have hu : StatisticalMechanics.shift (Tree.offset T x (.inr j) k)
            (StatisticalMechanics.shift o ζ) = StatisticalMechanics.shift (Tree.anchor T x k) ζ := by
          funext y
          simp only [StatisticalMechanics.shift,Tree.offset,o,← add_assoc,add_sub_cancel]
        exact (ih k (Nat.le_of_lt_succ hk') ζ).trans
          (congrArg (Tree.result hν e F G h k).val hu.symm)
      rw [Scheme.step,Tree.result_chain]
      exact advance hν e F G hr.bounded h.pos P X hp _ (hr.wall j) τ

include hr in
theorem value : closed ν f N (S.program A B x) = Tree.value hν e F G h := by
  rw [close ν hr.bounded,Tree.value,Tree.expectation]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [live,Scheme.program,Scheme.value_merge]
  exact prod_congr rfl fun i _ => branch hν e F G h hr i σ

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
