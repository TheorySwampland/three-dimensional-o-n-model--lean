module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Layer

/-! Use the original wall packet on each chain. Only the matching layer multiplies the extra test into its child product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)
variable (z : Layer R T A B x)

def advance (X : Family R T B x) : Family R T B x
  | .inl i => Eliminate.Wall.includeAt (entry_exit h.pos R T x (.inl i))
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2)
  | .inr i => Wall.packet e F G (ν := ν) h.pos (join h z (.inr i) X) (s.2.2 i)

def levels : ℕ → Family R T B x
  | 0 => 0
  | n+1 => advance hν e F G h z (levels n)

theorem stable (n : ℕ) (i : Branch s)
    (hi : (Forest.subtree A B x univ i).card ≤ n) :
    levels hν e F G h z (n+1) i = levels hν e F G h z n i := by
  induction n generalizing i with
  | zero =>
    have hi' : i ∈ Forest.subtree A B x univ i :=
      Forest.mem_subtree.mpr ⟨mem_univ _,Or.inl rfl⟩
    exact (not_lt_of_ge hi (card_pos.mpr ⟨i,hi'⟩)).elim
  | succ n ih =>
    cases i with
    | inl i => rfl
    | inr i =>
      have he : join h z (.inr i) (levels hν e F G h z (n+1)) =
          join h z (.inr i) (levels hν e F G h z n) := by
        have hmerge := merge_congr h (.inr i) (X := levels hν e F G h z (n+1))
          (Y := levels hν e F G h z n) (fun j hj => ih j
            (Nat.le_of_lt_succ ((Forest.child_subtree_card_lt h.outer h.finer hj).trans_le hi)))
        exact Subtype.ext (funext fun σ => congrArg (z.read (some (.inr i)) σ * ·)
          (congrFun (congrArg Subtype.val hmerge) σ))
      exact congrArg (fun X => Wall.packet e F G (ν := ν) h.pos X (s.2.2 i)) he

def rooted : Family R T B x := levels hν e F G h z (Fintype.card (Branch s))

theorem rooted_eq : rooted hν e F G h z = advance hν e F G h z (rooted hν e F G h z) := by
  funext i
  exact (stable hν e F G h z _ i (card_le_univ _)).symm

/-- The scalar magnetic reading of the entire marked graph. -/
def reading : ℝ := mean ν z (rooted hν e F G h z)

theorem rooted_leg (i : Leg s) :
    (rooted hν e F G h z (.inl i)).val = (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val := by
  rw [rooted_eq]
  rfl

theorem rooted_chain (i : Chain s) :
    rooted hν e F G h z (.inr i) =
      Wall.packet e F G (ν := ν) h.pos (join h z (.inr i) (rooted hν e F G h z)) (s.2.2 i) := by
  exact congrFun (rooted_eq hν e F G h z) (.inr i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
