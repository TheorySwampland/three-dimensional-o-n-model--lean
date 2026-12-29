module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Sample
import Mathlib.Tactic.Linarith

/-! High digits can be restored in a finite marginal of the critical free state. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Mutual
open NonGaussian (betaChi)

theorem free {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (A B : Finset Sweep.Site) (hAB : Disjoint A B) {k m : ℕ} (hkm : k ≤ m)
    {D : Finset Plane.Bit} (hD : Plane.block m A ∪ Plane.block m B ⊆ D) :
    let μ := Plane.data ν
    let hd := Plane.block_disjoint m hAB
    let hs := Plane.block_mono hkm (Finset.Subset.refl A)
    let ht := Plane.block_mono hkm (Finset.Subset.refl B)
    Close (2 * (Plane.Tail.quota betaChi A k + Plane.Tail.quota betaChi B k))
      (finiteJoint μ D hd)
      (((attachPattern hs).tensor (attachPattern ht)).map (finiteJoint μ D (hd.mono hs ht))) := by
  intro μ hd hs ht
  let S := Plane.block m A \ Plane.block k A
  let T := Plane.block m B \ Plane.block k B
  let d := fun i : Plane.Bit => Plane.Weight.price betaChi i.2
  have h := reset_finiteJoint (μ := μ) hd hs ht hD d
    (fun i _ => Plane.Weight.price_nonneg _ _) (fun i _ => Plane.Weight.free_pair hν i)
  dsimp only at h
  rw [← attach_restricted, restrictBoth_finiteJoint μ hd hs ht hD] at h
  refine h.mono ?_
  change (8 * ∑ i ∈ S ∪ T, d i) ≤ _
  rw [Finset.sum_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]
  have h₁ := Plane.Tail.remainder betaChi A hkm
  have h₂ := Plane.Tail.remainder betaChi B hkm
  rw [← Finset.mul_sum] at h₁ h₂
  change 4 * (∑ i ∈ S, d i) ≤ _ at h₁
  change 4 * (∑ i ∈ T, d i) ≤ _ at h₂
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel.Tail
end
