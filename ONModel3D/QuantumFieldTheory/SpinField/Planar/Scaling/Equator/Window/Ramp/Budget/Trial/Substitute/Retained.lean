module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Localized

/-! Lift the local perturbation bound to all the retained reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open Magnetic.Joint (bad localized)
open LayerBridge.Surface (InRegion)

variable {T Q : Finset Site} {j : Tag} {v b : ℝ} {K : Finset White.Tag} {B : Finset Tag}

/-- The exclusion depends only on reports supported inside the parent
region. All exterior reports stay in the mixed conditioning record. -/
theorem Perturbation.localize (h : Magnetic.Joint.Separated T K D B A)
    (hν : InRegion betaChi U ν) (hL : L ∪ Z ⊆ U) (hZ : Disjoint Z L)
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (hq : Q ⊆ T) (hj : j.2.1 ⊆ T)
    (hb : (Magnetic.law ν X B).real (bad ν X U (L ∪ Z) K B j Q v) ≤ b) :
    Perturbation ν X U L Z Q D A j v b (bad ν X U (L ∪ Z) K B j Q v) := by
  have hu := ht.trans sdiff_subset
  have w : History ν U L Z K B :=
    ⟨(hν U (Subset.refl _)).window,subset_union_left.trans hL,
      subset_sdiff.mpr ⟨subset_union_right.trans hL,hZ⟩,
      fun i hi => hu (h.white_in i hi),fun i hi => (h.signs_in i hi).trans hu⟩
  exact (Perturbation.joint w (hj.trans hu) hb).extend h.white h.signs
    (fun p hp => localized h hν hL ht hn X p hq hj hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
