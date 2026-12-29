module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer

open Filter MeasureTheory Finset UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit block data sample layer place block_union block_mono block_disjoint mem_block)
open Scaling.Equator.Plane.Limit (eventually_layer)

abbrev Region := ℕ → Finset Sweep.Site

def patch (Y Z : Region) : Patch := fun i _ => Y i ∪ Z i

def law (p : Index) := data (sample p.2.1)

variable {ι : Type} (Y Z : ι → Region)

def holes (S : Finset ι) (i : ℕ) := S.biUnion fun j => Y j i

def separated (i : ℕ) : Prop :=
  (∀ j, Disjoint (Y j i) (Z j i)) ∧
  ∀ j k, j ≠ k → Disjoint (Y j i ∪ Z j i) (Y k i ∪ Z k i)

def fits (p : Index) : Prop :=
  separated Y Z p.1 ∧ ∀ j, Y j p.1 ∪ Z j p.1 ⊆ layer p.2.1

theorem eventually_fits [Finite ι] {l : Filter ℕ} (h : ∀ᶠ i in l, separated Y Z i) :
    ∀ᶠ p in mesh l, fits Y Z p := by
  apply eventually_mesh.mpr
  filter_upwards [h] with i hi
  filter_upwards [eventually_all.mpr (fun j => eventually_layer (Y j i ∪ Z j i))] with n hn
  exact .of_forall fun _ => ⟨hi,hn⟩

def cut (p : Index) : Forecast.Cut ι (Patch.total p) := by
  classical
  exact if h : fits Y Z p then
    ⟨fun j => block p.2.2 (Y j p.1), fun j => block p.2.2 (Z j p.1),
      fun j => block_mono le_rfl (subset_union_left.trans (h.2 j)),
      fun j => block_mono le_rfl (subset_union_right.trans (h.2 j)),
      fun j => block_disjoint _ (h.1.1 j),
      fun j k hjk => by
        rw [← block_union,← block_union]
        exact block_disjoint _ (h.1.2 j k hjk)⟩
  else
    ⟨fun _ => ∅,fun _ => ∅,fun _ => empty_subset _,fun _ => empty_subset _,
      fun _ => disjoint_empty_left _,fun _ _ _ => by simp⟩

variable {Y Z} {p : Index}

theorem cut_Y (h : fits Y Z p) (j : ι) :
    (cut Y Z p).Y j = block p.2.2 (Y j p.1) := by
  rw [cut,dite_eq_left h]

theorem cut_Z (h : fits Y Z p) (j : ι) :
    (cut Y Z p).Z j = block p.2.2 (Z j p.1) := by
  rw [cut,dite_eq_left h]

theorem cut_union (h : fits Y Z p) (S : Finset ι) :
    S.biUnion (cut Y Z p).Y = block p.2.2 (holes Y S p.1) := by
  ext b
  simp only [mem_biUnion,cut_Y h,mem_block,holes]
  constructor
  · rintro ⟨j,hj,hb,hk⟩
    exact ⟨⟨j,hj,hb⟩,hk⟩
  · rintro ⟨⟨j,hj,hb⟩,hk⟩
    exact ⟨j,hj,hb,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Layer
end
