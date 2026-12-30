module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost

/-! Actual lattice readings for every branch. The recursion stabilizes
after at most the number of branches, including in an empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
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
    (h : Fits R T A B x)

/-- At a leaf read the spin in its own unit. At a chain, merge all
child readings first and apply the actual Gram subtractions. -/
def step (X : Family R T B x) : Family R T B x
  | .inl i => Eliminate.Wall.includeAt (entry_exit h.pos R T x (.inl i))
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2)
  | .inr i => Wall.packet e F G (ν := ν) h.pos (merge h (.inr i) X) (s.2.2 i)

def build : ℕ → Family R T B x
  | 0 => 0
  | n+1 => step hν e F G h (build n)

theorem build_stable (n : ℕ) (i : Branch s)
    (hi : (Forest.subtree A B x univ i).card ≤ n) :
    build hν e F G h (n+1) i = build hν e F G h n i := by
  induction n generalizing i with
  | zero =>
    have hi' : i ∈ Forest.subtree A B x univ i :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hi'⟩)).elim
  | succ n ih =>
    cases i with
    | inl i => rfl
    | inr i =>
      have he : merge h (.inr i) (build hν e F G h (n+1)) =
          merge h (.inr i) (build hν e F G h n) := by
        refine merge_congr h _ fun j hj => ih j ?_
        exact Nat.le_of_lt_succ ((Forest.child_subtree_card_lt h.outer h.finer hj).trans_le hi)
      exact congrArg (fun X => Wall.packet e F G (ν := ν) h.pos X (s.2.2 i)) he

def result : Family R T B x := build hν e F G h (Fintype.card (Branch s))

theorem result_eq : result hν e F G h = step hν e F G h (result hν e F G h) := by
  funext i
  exact (build_stable hν e F G h _ i (card_le_univ _)).symm

/-- The scalar magnetic reading of the entire marked graph. -/
def value : ℝ := expectation ν A (result hν e F G h)

theorem result_leg (i : Leg s) :
    (result hν e F G h (.inl i)).val = (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val := by
  rw [result_eq]
  rfl

theorem result_chain (i : Chain s) :
    result hν e F G h (.inr i) =
      Wall.packet e F G (ν := ν) h.pos (merge h (.inr i) (result hν e F G h)) (s.2.2 i) := by
  exact congrFun (result_eq hν e F G h) (.inr i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
