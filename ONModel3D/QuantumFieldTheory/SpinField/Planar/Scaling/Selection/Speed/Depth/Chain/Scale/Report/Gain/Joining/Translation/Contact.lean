module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Parent

/-! Use the same contact relation both for the gas and for the marked sets transferred to the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology


open Reference Vacuum

variable {I X : Type} {S : Finset I} {G : Mesh X} {U : I → Finset X} {P : Finset X}

def contact (G : Mesh X) : Gas X where
  clash x y := dist (G.center y) (G.center x) ≤ G.radius
  self _ := by simpa using G.nonneg
  symm h := by rwa [dist_comm]

theorem mesh_hits (h : ∀ i ∈ S, U i ⊆ G.cells) (P : Finset X) :
    hits (contact G) U S P = G.hits S U P := by
  ext i
  rw [hits,Mesh.hits,mem_filter,mem_filter]
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    by_contra he
    apply hn
    intro x hx y hy hh
    exact he ⟨x,mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨h i hi hx,hh⟩⟩,hx⟩
  rintro ⟨hi,x,hx,hu⟩
  obtain ⟨y,hy,hb⟩ := mem_biUnion.mp hx
  exact ⟨hi,fun ha => ha x hu y hy (mem_filter.mp hb).2⟩

theorem mesh_edges (h : ∀ i ∈ S, U i ⊆ G.cells) :
    edges (contact G) U S = G.neighbors S U :=
  funext fun i => mesh_hits h (U i)

def send (R : Register X) (j : ℕ) (U : I → Finset X) (i : I) :=
  (U i).image (R.parent j)

theorem send_subset (R : Register X) (j : ℕ) (U : I → Finset X) (V : Finset I) :
    ((R.current j ∪ V.biUnion U).image (R.parent j)) ⊆
      (Joining.Precision.Partition.next R j (V.biUnion (send R j U))).current (j+1) := by
  rw [Register.current,Register.current,Register.step]
  simp only [Joining.Precision.Partition.next,Joining.Precision.Partition.record_eq R j _ j le_rfl,
    ite_true,image_union]
  refine Subset.trans (union_subset_union Subset.rfl ?_) subset_union_left
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hy⟩

theorem carry {H J : Gas X} {p : X → X} {T : Finset (Finset X)} {M : Finset X}
    (x : X) (hh : ∀ y z, H.clash y z → J.clash (p y) (p z)) (hp : P.image p ⊆ M) :
    available J (parent p x) T M ⊆ distant H T P := by
  intro s hs
  obtain ⟨ht,ha⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨ht,fun i hi j hj he => ?_⟩
  rw [parent,ite_eq_left (show s.Nonempty from ⟨i,hi⟩)] at ha
  exact ha _ (mem_image_of_mem _ hi) _ (hp (mem_image_of_mem _ hj)) (hh i j he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
