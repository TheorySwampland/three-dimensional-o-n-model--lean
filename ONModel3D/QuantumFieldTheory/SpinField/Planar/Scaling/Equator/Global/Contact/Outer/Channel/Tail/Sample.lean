module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Sum
import Mathlib.Tactic.Linarith

/-! The actual finite-box tail error is controlled by the two geometric
digit sums, independently of the size of the environment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open Filter UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open NonGaussian (betaChi)
open scoped Topology

theorem sampled (A B : Finset Sweep.Site) (hAB : Disjoint A B) {n k m : ℕ} (hkm : k ≤ m)
    (hA : A ⊆ Plane.layer n) (hB : B ⊆ Plane.layer n) :
    let μ := Plane.data (Plane.sample n)
    let F := Plane.block m (Plane.layer n)
    let hd := Plane.block_disjoint m hAB
    let hs := Plane.block_mono hkm (Finset.Subset.refl A)
    let ht := Plane.block_mono hkm (Finset.Subset.refl B)
    Close (2 * (Plane.Tail.quota betaChi A k + Plane.Tail.quota betaChi B k))
      (finiteJoint μ F hd)
      (((attachPattern hs).tensor (attachPattern ht)).map (finiteJoint μ F (hd.mono hs ht))) := by
  intro μ F hd hs ht
  have hF : Plane.block m A ∪ Plane.block m B ⊆ F :=
    Finset.union_subset (Plane.block_mono le_rfl hA) (Plane.block_mono le_rfl hB)
  let S := Plane.block m A \ Plane.block k A
  let T := Plane.block m B \ Plane.block k B
  let d := fun i : Plane.Bit => Plane.Weight.price betaChi i.2
  have hi (i : Plane.Bit) (hi : i ∈ S ∪ T) : i.1 ∈ Plane.layer n := by
    rcases Finset.mem_union.mp hi with hi | hi
    · have h : i ∈ Plane.block m A := (Finset.mem_sdiff.mp hi).1
      exact hA (Finset.mem_product.mp h).1
    · have h : i ∈ Plane.block m B := (Finset.mem_sdiff.mp hi).1
      exact hB (Finset.mem_product.mp h).1
  have h := reset_finiteJoint (μ := μ) hd hs ht hF d
    (fun i _ => Plane.Weight.price_nonneg _ _) (fun i h => Plane.Weight.sample_pair n i (hi i h))
  dsimp only at h
  rw [← attach_restricted, restrictBoth_finiteJoint μ hd hs ht hF] at h
  refine h.mono ?_
  change (8 * ∑ i ∈ S ∪ T, d i) ≤ _
  rw [Finset.sum_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]
  have h₁ := Plane.Tail.remainder betaChi A hkm
  have h₂ := Plane.Tail.remainder betaChi B hkm
  rw [← Finset.mul_sum] at h₁ h₂
  change 4 * (∑ i ∈ S, d i) ≤ _ at h₁
  change 4 * (∑ i ∈ T, d i) ≤ _ at h₂
  linarith only [h₁,h₂]

theorem sampled_error_tendsto (A B : Finset Sweep.Site) :
    Tendsto (fun k => 2 * (Plane.Tail.quota betaChi A k + Plane.Tail.quota betaChi B k))
      atTop (𝓝 0) := by
  simpa only [add_zero, mul_zero] using
    ((Plane.Tail.small betaChi A).add (Plane.Tail.small betaChi B)).const_mul (2 : ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
