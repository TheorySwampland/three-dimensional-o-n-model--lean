module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Route
import Mathlib.Tactic.Linarith

/-! Place the bounded replacements inside disjoint closed child boxes, even when the observation touches the boundary of its own support. -/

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

variable (g : Place R A B x p O)

include h g in
theorem off_box {i : Branch s} (hi : i ∈ Forest.children A B x univ (target p))
    {v : Site} (hv : position (spacing T) v ∈ O) :
    v ∉ move (anchor T x i) (box (exitAt R T B x i)) := by
  intro hz
  have hn : ‖v - anchor T x i‖ ≤ (exitAt R T B x i : ℝ) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    change ‖anchor T x i + u - anchor T x i‖ ≤ _
    rw [add_sub_cancel_left]
    exact mem_box_norm.mp hu
  have hh := dist_triangle (position (spacing T) v) (position (spacing T) (anchor T x i))
    (Diagram.center x (first i))
  rw [physical_dist] at hh
  have ha : dist (position (spacing T) (anchor T x i)) (Diagram.center x (first i)) ≤
      (spacing T).val := Collision.rounded_dist ..
  have hb := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((h.large i).trans (entry_exit h.pos R T x i))) (spacing T).property.le
  rw [Nat.cast_ofNat] at hb
  linarith only [hb,show 0 < (spacing T).val from (spacing T).property,g.away i hi _ hv,hh,ha,mul_le_mul_of_nonneg_left hn (spacing T).property.le,
    h.last_le i,Diagram.positive (Nat.cast_pos.mpr h.pos) x (last i)]

def atLayer (T : ℝ) (x : Data s) (a : Option (Branch s)) (j : Branch s) :=
  anchor T x j - basePoint T x a

def patch (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (a : Option (Branch s)) (j : Branch s) :=
  ((atLayer T x a j + ·) '' (box (exitAt R T B x j) : Set Site))

theorem patch_eq (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (a : Option (Branch s)) (j : Branch s) :
    patch R T B x a j = move (atLayer T x a j) (box (exitAt R T B x j)) := by
  ext v
  exact ⟨fun ⟨y,hy,he⟩ => Finset.mem_map.mpr ⟨y,hy,he⟩,fun hv =>
    let ⟨y,hy,he⟩ := Finset.mem_map.mp hv
    ⟨y,hy,he⟩⟩

include h in
theorem boxes_apart (a : Option (Branch s)) :
    Set.PairwiseDisjoint (children A B x univ a : Set (Branch s)) (patch R T B x a) := by
  intro i hi j hj hij
  change Disjoint (patch R T B x a i) (patch R T B x a j)
  rw [patch_eq,patch_eq]
  exact Finset.disjoint_coe.mpr ((h.disjoint a (basePoint T x a) hi hj hij).mono
    (Box.move_box_mono _ (by omega)) (Box.move_box_mono _ (by omega)))

include h g in
theorem boxes_clear (a : Option (Branch s)) :
    Disjoint (domain O p T x a) (⋃ j ∈ children A B x univ a, patch R T B x a j) := by
  unfold domain
  split
  · rename_i ha
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v,hv,rfl⟩ hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j,hj,u,hu,he⟩ := hy
    apply off_box h g (ha.symm ▸ hj) hv
    change atLayer T x a j + u = -basePoint T x a + v at he
    rw [atLayer,sub_eq_neg_add,add_assoc] at he
    exact Finset.mem_map.mpr ⟨u,hu,add_left_cancel he⟩
  exact Set.disjoint_empty _ |>.symm

include h g in
theorem boxes_fit (i : Branch s) :
    domain O p T x (some i) ∪ (⋃ j ∈ kids A B x i, patch R T B x (some i) j) ⊆
      box (entry R T B x i) := by
  refine Set.union_subset ?_ ?_
  · unfold domain
    split
    · rename_i hi
      rintro _ ⟨v,hv,rfl⟩
      exact in_parent h g hi hv
    exact Set.empty_subset _
  refine Set.iUnion_subset fun j => Set.iUnion_subset fun hj => ?_
  rw [patch_eq]
  exact Finset.coe_subset.mpr ((Box.move_box_mono _ (show exitAt R T B x j ≤ 4 * exitAt R T B x j by omega)).trans
    ((h.subset hj).trans (Critical.Cut.box_subset (Nat.sub_le _ _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
