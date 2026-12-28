module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Probability

/-! # A mixed record estimate for a trial and a new truth wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open LayerBridge.Surface (InRegion)

variable {κ ν : Channel.State} {X : ℝ} {U J T Q : Finset Site}
    {D : Finset White.Tag} {A R : Finset Tag} {c : Copies X D 1} {j : Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {r q : ℕ} {b v : ℝ}

/-- Compare two posteriors with the same pins before and after using
all local Gaussian and magnetic answers. The actual experiment may
include further magnetic windows. -/
theorem pinned (hκ : IsFreeBoundaryState betaChi κ) (hν : InRegion betaChi U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J) (hq : Q ⊆ T)
    (hw : Lattice κ (T \ Q) (A ∪ c.labels) m B)
    (hs : Lattice κ T (insert j A ∪ c.labels) m B)
    (hB : ∀ i k, B i k = B k i) (hc : Disjoint (insert j A) c.labels)
    (hj : j ∉ A) (ha : A ⊆ R) (h : Control A c j m B r q b)
    (hv : 0 < v) (hv' : v ≤ 1) :
    (law ν X R).real (bad ν X U J D A j Q v) ≤
      6 * allowance v b r (insert j A) q := by
  have hu : T ⊆ U := ht.trans sdiff_subset
  have hd := old_white_inside c hw.inside
  have hq' := hq.trans ht
  have hu' := union_subset hJ (hq.trans hu)
  have ht' := pinned_remainder ht hn Q
  refine bad_real_le X (hν U (Subset.refl _)).window hJ
    (fun i hi => hu (mem_sdiff.mp (hd i hi)).1)
    (fun i hi => (hw.inside i (mem_union_left _ hi)).trans (sdiff_subset.trans hu)) ha
    ((hs.inside j (mem_union_left _ (mem_insert_self _ _))).trans hu) hq'
    hv hv' (allowance_nonneg hv h.nonneg _ _ _) ?_ ?_
  · intro σ
    exact h.wall_le hc (hw.word hκ hB hν hu' ht'.1 ht'.2 X (blank σ)) hB hv
  · intro σ i
    exact h.trial_le hc (hs.word hκ hB hν hJ ht hn X (blank σ)) hB hj hv i

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
