module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Join

/-! A separated pair with pre-existing measurements. Even on an event
depending on all the measurements, only the central strip incurs a
Gaussian likelihood cost. Both endpoint regions may carry exact spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian Buffer
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {J P U W : Finset Site} {l b F : ℝ}

theorem event (hν : InRegion betaChi U ν) (X : ℝ) (Y : Panel) (hl : 0 < l)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*l ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (s : Split ν (outside (J ∪ P) W Y.support l) (inside W Y.support l) b) (hb : 0 ≤ b)
    (hg : ∀ E : Set Sample, (∫ p in E, max (middle ν X U (J ∪ P) W Y l p) 0 ∂White.law ν X)
      ≤ F * Real.sqrt ((White.law ν X).real E)) (E : Set Sample) :
    (∫ p in E, max (increment ν X U J P W Y p) 0 ∂White.law ν X) ≤
      (b + 12 + F) * Real.sqrt ((White.law ν X).real E) := by
  let A := outside (J ∪ P) W Y.support l
  let B := inside W Y.support l
  let L := part Y (far W Y.support l)
  let R := part Y (near W Y.support l)
  have hA : A ⊆ U := union_subset ha ((filter_subset _ _).trans hs)
  have hB : B ⊆ U := union_subset hw ((filter_subset _ _).trans hs)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hl.not_ge ((remain hl.le hv x hy x hx).trans_eq (dist_self x))
  have he : Bridge.tags (part Y (side W Y.support l)) = Bridge.tags L ∪ Bridge.tags R := by
    rw [side,tag_union,union_comm]
  have hm : Estimate ν X (middle ν X U (J ∪ P) W Y l) F :=
    ⟨(White.log_integrable ν X U (J ∪ P ∪ W) (Bridge.tags Y)).sub
      (White.log_integrable ν X U (J ∪ P ∪ W) (Bridge.tags (part Y (side W Y.support l)))),hg⟩
  unfold middle at hm
  rw [he] at hm
  have hk : Bridge.tags L ∪ Bridge.tags R ⊆ Bridge.tags Y := by
    rw [← he]
    exact tag_subset Y side_subset
  exact (join X hν hA hB hd (show J ⊆ J ∪ P from subset_union_left)
    (show J ∪ P ⊆ A from subset_union_left) (show W ⊆ B from subset_union_left)
    (tag_site (Y := L) subset_union_right) (tag_site (Y := R) subset_union_right)
    hk (tag_site hs) s hb hm).event E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
