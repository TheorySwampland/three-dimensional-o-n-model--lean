module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
import Mathlib.Tactic.Linarith

/-! A single digit estimate restores the discarded high digits in both
the finite thermal sample and its limiting free row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open Equator.Contact.Outer.Channel (Close)
open Equator.Contact.Outer.Channel.Tail (attachPattern)
open scoped Topology
open Equator.Contact.Outer.Channel.Tail (reset_finiteJoint attach_restricted)
open Equator.Plane (block block_mono block_disjoint layer data)

theorem restore (β : ℝ) {μ : ProbabilityMeasure (Equator.Plane.Bit → Bool)}
    (A B : Finset Sweep.Site) (hAB : Disjoint A B) {k m : ℕ} (hkm : k ≤ m)
    {D : Finset Equator.Plane.Bit} (hD : block m A ∪ block m B ⊆ D)
    (hp : ∀ i ∈ D, Equator.Plane.Bit.Pair μ i (Equator.Plane.Weight.price β i.2)) :
    let hd := block_disjoint m hAB
    let hs := block_mono hkm (Finset.Subset.refl A)
    let ht := block_mono hkm (Finset.Subset.refl B)
    Close (2 * (Equator.Plane.Tail.quota β A k + Equator.Plane.Tail.quota β B k))
      (finiteJoint μ D hd)
      (((attachPattern hs).tensor (attachPattern ht)).map (finiteJoint μ D (hd.mono hs ht))) := by
  intro hd hs ht
  let S := block m A \ block k A
  let T := block m B \ block k B
  let d := fun i : Equator.Plane.Bit => Equator.Plane.Weight.price β i.2
  have h := reset_finiteJoint (μ := μ) hd hs ht hD d
    (fun i _ => Equator.Plane.Weight.price_nonneg _ _) (fun i hi => hp i (hD
      (Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset hi)))
  dsimp only at h
  rw [← attach_restricted, restrictBoth_finiteJoint μ hd hs ht hD] at h
  refine h.mono ?_
  change (8 * ∑ i ∈ S ∪ T, d i) ≤ _
  rw [Finset.sum_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]
  have h₁ := Equator.Plane.Tail.remainder β A hkm
  have h₂ := Equator.Plane.Tail.remainder β B hkm
  rw [← Finset.mul_sum] at h₁ h₂
  change 4 * (∑ i ∈ S, d i) ≤ _ at h₁
  change 4 * (∑ i ∈ T, d i) ≤ _ at h₂
  linarith only [h₁,h₂]

theorem sampled (β : Length.Band) (A B : Finset Sweep.Site) (hAB : Disjoint A B) {n k m : ℕ} (hkm : k ≤ m)
    (hA : A ⊆ layer n) (hB : B ⊆ layer n) :
    let μ := data (Surface.sample β n)
    let F := block m (layer n)
    let hd := block_disjoint m hAB
    let hs := block_mono hkm (Finset.Subset.refl A)
    let ht := block_mono hkm (Finset.Subset.refl B)
    Close (2 * (Equator.Plane.Tail.quota β A k + Equator.Plane.Tail.quota β B k))
      (finiteJoint μ F hd)
      (((attachPattern hs).tensor (attachPattern ht)).map (finiteJoint μ F (hd.mono hs ht))) := by
  intro μ F hd hs ht
  have hF : block m A ∪ block m B ⊆ F :=
    Finset.union_subset (block_mono le_rfl hA) (block_mono le_rfl hB)
  apply restore β A B hAB hkm hF
  intro i hi
  exact (Equator.Plane.Weight.cube β
    (Equator.Plane.Weight.member.mpr (Equator.Plane.mem_block.mp hi).1)).pair

theorem error_tendsto (β : ℝ) (A B : Finset Sweep.Site) :
    Tendsto (fun k => 2 * (Equator.Plane.Tail.quota β A k + Equator.Plane.Tail.quota β B k))
      atTop (𝓝 0) := by
  simpa only [add_zero, mul_zero] using
    ((Equator.Plane.Tail.small β A).add (Equator.Plane.Tail.small β B)).const_mul (2 : ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Tail
end
