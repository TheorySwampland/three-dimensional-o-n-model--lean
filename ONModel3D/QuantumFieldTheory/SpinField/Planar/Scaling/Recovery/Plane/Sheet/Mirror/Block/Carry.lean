module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Light.Wave (restrictBits)
open Scaling.Equator.Plane (word)
open UniqueCFT.Entropy (readPattern)

theorem hit_union (a : Row (s ∪ t)) (σ : Config) :
    σ ∈ hit a ↔ σ ∈ hit (restrictBits Finset.subset_union_left a) ∩
      hit (restrictBits Finset.subset_union_right a) := by
  refine ⟨fun h => ?_,fun h => hit_iff.mpr fun i => ?_⟩
  · exact ⟨hit_iff.mpr fun i => hit_iff.mp h ⟨i,Finset.mem_union_left _ i.prop⟩,
      hit_iff.mpr fun i => hit_iff.mp h ⟨i,Finset.mem_union_right _ i.prop⟩⟩
  rcases Finset.mem_union.mp i.prop with hi|hi
  · exact hit_iff.mp h.1 ⟨i,hi⟩
  exact hit_iff.mp h.2 ⟨i,hi⟩

theorem hit_identify (a b : Row s) {σ : Config} (ha : σ ∈ hit a) (hb : σ ∈ hit b) :
    a = b := (show readPattern s (word σ) = a from ha).symm.trans hb

def alignedRows (x y : Row s) (a b : Row (s ∪ t)) : Prop :=
  restrictBits Finset.subset_union_left a = x ∧ restrictBits Finset.subset_union_left b = y ∧
    restrictBits Finset.subset_union_right a = restrictBits Finset.subset_union_right b

namespace Gate

variable {x y : Row s} (B : Gate x y) {a b : Row (s ∪ t)}

theorem carries (hd : Disjoint s t) (h : alignedRows x y a b) (σ : Config) :
    B.change σ ∈ hit b ↔ σ ∈ hit a := by
  rw [hit_union b,hit_union a,h.1,h.2.1,h.2.2]
  exact B.sends hd _ _

theorem identifies (hd : Disjoint s t) {σ : Config} (ha : σ ∈ hit a)
    (hx : σ ∈ hit x) (hb : B.change σ ∈ hit b) : alignedRows x y a b := by
  rw [hit_union] at ha hb
  exact ⟨hit_identify _ _ ha.1 hx,hit_identify _ _ hb.1 ((B.hit_change σ).mpr hx),
    hit_identify _ _ ha.2 ((B.sends hd _ σ).mp ⟨(B.hit_change σ).mpr hx,hb.2⟩).2⟩

theorem carries_joint (hd : Disjoint s t) (h : alignedRows x y a b) {u : Finset Bit}
    (hu : Disjoint (s ∪ t) u) (z : Row u) (σ : Config) :
    B.change σ ∈ hit b ∩ hit z ↔ σ ∈ hit a ∩ hit z := by
  have hs : Disjoint s u := hu.mono_left Finset.subset_union_left
  have hx : σ ∈ hit a → σ ∈ hit x := fun ha => h.1 ▸ ((hit_union a σ).mp ha).1
  refine ⟨fun hb => ?_,fun ha => ⟨(B.carries hd h σ).mpr ha.1,
    ((B.sends hs z σ).mpr ⟨hx ha.1,ha.2⟩).2⟩⟩
  have ha := (B.carries hd h σ).mp hb.1
  exact ⟨ha,((B.sends hs z σ).mp ⟨(B.hit_change σ).mpr (hx ha),hb.2⟩).2⟩

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
