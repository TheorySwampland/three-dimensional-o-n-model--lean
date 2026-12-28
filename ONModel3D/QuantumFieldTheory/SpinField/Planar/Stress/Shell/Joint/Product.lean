module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Channel

/-!
# Independent arms

The common interface consists of one input section per arm. Pinning
the interface and then reading every output section gives a product of
the individual conditional densities.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] (c : K → Channel I)

def sites : Finset I := Finset.univ.biUnion fun k => (c k).site
def inputs : Finset I := Finset.univ.biUnion fun k => (c k).inner
def outputs : Finset I := Finset.univ.biUnion fun k => (c k).outer

def DisjointArm : Prop := Pairwise fun k l => Disjoint (c k).site (c l).site

def view (a : I → Circle) := ∏ k, (c k).output a
def route (a b : I → Circle) := ∏ k, (c k).kernel a b
def density (b : I → Circle) := ∏ k, (c k).weight b
def sourceRatio (b : I → Circle) := ∏ k, (c k).ratio b
def cost : ℝ := ∏ k, (c k).cost

theorem input_inside : inputs c ⊆ sites c :=
  Finset.biUnion_mono fun k _ => (c k).inside

theorem output_inside : outputs c ⊆ sites c :=
  Finset.biUnion_mono fun k _ => (c k).outside

theorem reads_density : Reads (density c) (sites c) := by
  intro z w h
  exact Finset.prod_congr rfl fun k _ => (c k).localWeight _ _ fun i hi =>
    h i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩)

theorem positive_density : Positive (density c) :=
  ⟨continuous_finsetProd _ fun k _ => (c k).positive.cont,
    fun z => Finset.prod_pos fun k _ => (c k).positive.pos z⟩

theorem positive_view : Positive (view c) :=
  ⟨continuous_finsetProd _ fun k _ => (c k).positive_output.cont,
    fun z => Finset.prod_pos fun k _ => (c k).positive_output.pos z⟩

theorem positive_ratio : Positive (sourceRatio c) :=
  ⟨continuous_finsetProd _ fun k _ => (c k).positive_ratio.cont,
    fun z => Finset.prod_pos fun k _ => (c k).positive_ratio.pos z⟩

theorem route_cont : Continuous (fun p : (I → Circle) × (I → Circle) => route c p.1 p.2) :=
  continuous_finsetProd _ fun k _ => (c k).continuous_kernel

theorem reads_route (b : I → Circle) : Reads (fun a => route c a b) (outputs c) := by
  intro z w h
  exact Finset.prod_congr rfl fun k _ => (c k).reads_kernel _ _ _ fun i hi =>
    h i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩)

variable {c}

theorem DisjointArm.inter (hd : DisjointArm c) {U : K → Finset I}
    (hu : ∀ k, U k ⊆ (c k).site) (k : K) :
    Finset.univ.biUnion U ∩ (c k).site = U k := by
  ext i
  constructor
  · rintro h
    obtain ⟨h', hi⟩ := Finset.mem_inter.mp h
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h'
    have he : l = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne) (hu l hl) hi
    exact he ▸ hl
  · intro hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩, hu k hi⟩

theorem DisjointArm.input_inter (hd : DisjointArm c) (k : K) :
    inputs c ∩ (c k).site = (c k).inner :=
  hd.inter (fun k => (c k).inside) k

theorem DisjointArm.output_inter (hd : DisjointArm c) (k : K) :
    outputs c ∩ (c k).site = (c k).outer :=
  hd.inter (fun k => (c k).outside) k

theorem DisjointArm.output_exterior (hd : DisjointArm c) :
    outputs c ⊆ sites c \ inputs c := by
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨output_inside c hi, fun h => ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hi
  refine Finset.disjoint_left.mp (c k).separate hk ?_
  rw [← hd.input_inter k]
  exact Finset.mem_inter.mpr ⟨h, (c k).outside hk⟩

theorem DisjointArm.view_one (hd : DisjointArm c) :
    (∫ z, view c z ∂XY.product I) = 1 := by
  unfold view
  rw [integral_independent_prod hd (fun k => (c k).positive_output.cont)
    (fun k => (c k).reads_output.mono (c k).outside)]
  exact Finset.prod_eq_one fun k _ => (c k).target_pos.mass _

theorem DisjointArm.joint_eq (hd : DisjointArm c) (a b : I → Circle) :
    joint (outputs c) (inputs c) (density c) a b =
      ∏ k, joint (c k).outer (c k).inner (c k).weight a b := by
  unfold joint density
  rw [pinned_independent_prod hd (fun k => (c k).positive.cont) (fun k => (c k).localWeight)]
  refine Finset.prod_congr rfl fun k _ => ?_
  have he : (outputs c ∪ inputs c) ∩ (c k).site = (c k).outer ∪ (c k).inner := by
    rw [← hd.output_inter, ← hd.input_inter]
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, or_and_right]
  rw [he]
  refine pinned_congr _ _ fun i hi => ?_
  have hm := Finset.mem_union.mp hi
  have hs : i ∈ (c k).site := hm.elim (fun h => (c k).outside h) (fun h => (c k).inside h)
  have hiff : i ∈ outputs c ↔ i ∈ (c k).outer := by
    rw [← hd.output_inter k]
    simp [hs]
  simp [fixAngles, hiff]

theorem DisjointArm.given_eq (hd : DisjointArm c) (a b : I → Circle) :
    given (outputs c) (inputs c) (density c) a b = route c a b * view c a := by
  rw [given, hd.joint_eq]
  have he : pinned (inputs c) (density c) b = ∏ k, pinned (c k).inner (c k).weight b := by
    unfold density
    rw [pinned_independent_prod hd (fun k => (c k).positive.cont) (fun k => (c k).localWeight)]
    exact Finset.prod_congr rfl fun k _ => by rw [hd.input_inter]
  rw [he, ← Finset.prod_div_distrib, route, view, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => ((c k).kernel_mul a b).symm

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
