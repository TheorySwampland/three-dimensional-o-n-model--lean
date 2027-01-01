module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Window

/-! The chosen face determines one route from the root. At any join either the local observation or at most one child carries the selected variable. -/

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

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

open Network.Diagram.Forest (children subtree length)
variable {i j : Branch s} {a : Option (Branch s)}

def under (A B : ℝ) (x : Data s) (p : Option (Chain s)) (i : Branch s) : Prop :=
  ∃ j, target p = some j ∧ j ∈ subtree A B x univ i

def carries (A B : ℝ) (x : Data s) (p : Option (Chain s)) (a : Option (Branch s)) : Prop :=
  a.elim True (under A B x p)

include h in
theorem below_layer (i : Branch s) :
    (∃ j ∈ children A B x univ (some i), under A B x p j) ↔
      under A B x p i ∧ target p ≠ some i := by
  have ht := Forest.children_biUnion (x := x) h.outer h.finer (mem_univ i)
  constructor
  · rintro ⟨j,hj,k,hk,he⟩
    have hh := Finset.mem_biUnion.mpr ⟨j,hj,he⟩
    rw [ht,mem_erase] at hh
    exact ⟨⟨k,hk,hh.2⟩,fun he' => hh.1 (Option.some.inj (hk.symm.trans he'))⟩
  rintro ⟨⟨k,hk,he⟩,hne⟩
  have hh := mem_erase.mpr ⟨show k ≠ i from fun h => hne (h ▸ hk),he⟩
  rw [← ht] at hh
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hh
  exact ⟨j,hj,k,hk,hj'⟩

include h in
theorem under_leg (i : Leg s) : ¬ under A B x p (.inl i) := by
  intro hu
  have hn : target p ≠ some (.inl i) := by cases p <;> simp [target]
  obtain ⟨j,hj,_⟩ := (below_layer h _).mpr ⟨hu,hn⟩
  rw [Forest.no_child_leg h.outer h.finer] at hj
  exact notMem_empty _ hj

include h in
theorem sole (hi : i ∈ children A B x univ a) (hj : j ∈ children A B x univ a)
    (hn : i ≠ j) (ha : under A B x p i) : ¬under A B x p j := by
  obtain ⟨k,hk,he⟩ := ha
  rintro ⟨l,hl,hf⟩
  have hh := Option.some.inj (hl.symm.trans hk)
  subst l
  exact Finset.disjoint_left.mp (Forest.child_subtrees_disjoint h.valid h.outer h.finer a hi hj hn)
    he hf

include h in
theorem path_split (a : Option (Branch s)) (p : Option (Chain s)) :
    (target p = a ∨ ∃ j ∈ children A B x univ a, under A B x p j) ↔ carries A B x p a := by
  cases a with
  | some i =>
    rw [below_layer h]
    change _ ↔ under A B x p i
    exact ⟨fun h' => h'.elim (fun he => ⟨_,he,Forest.mem_subtree.mpr ⟨mem_univ i,Or.inl rfl⟩⟩)
      And.left,fun hi => or_iff_not_imp_left.mpr fun hn => ⟨hi,hn⟩⟩
  | none =>
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    cases p with
    | none => exact Or.inl rfl
    | some i =>
      have hh : Sum.inr i ∈ (Forest.roots A B x univ).biUnion (subtree A B x univ) := by
        rw [Forest.roots_biUnion h.outer h.finer]
        exact mem_univ _
      obtain ⟨j,hj,he⟩ := mem_biUnion.mp hh
      exact Or.inr ⟨j,hj,_,rfl,he⟩

include h in
theorem no_double (ha : target p = a) :
    ¬ ∃ j ∈ children A B x univ a, under A B x p j := by
  cases a with
  | some i => exact fun h' => ((below_layer h _).mp h').2 ha
  | none =>
    rintro ⟨j,_,_,hj,_⟩
    rw [ha] at hj
    contradiction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
