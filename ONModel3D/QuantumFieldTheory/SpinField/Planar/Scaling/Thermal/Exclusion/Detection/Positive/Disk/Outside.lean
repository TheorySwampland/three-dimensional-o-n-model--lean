module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Compose

/-! Continuous exterior multipliers on the observed magnetic
plane and their formula on dense trial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base rim trial readings radial density)
open Cross.Plane (State value agrees measured)
open CenterPlane (observed measurable_observed)

variable (U : Exterior h)

theorem outside_depends : DependsOn U.val (plane 0) :=
  fun _ _ he => U.property fun i hi => he i hi.1

theorem outside_square (x : State) :
    MemLp (⇑U.val * value x) 2 vacuum :=
  (U.val.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) vacuum).smul
    (Cross.Plane.square x)

def outside (x : State) : State :=
  ⟨(outside_square U x).toLp _,mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,((measurable_observed U.val.continuous.measurable (outside_depends U)).mul
      (measured x)).stronglyMeasurable,(outside_square U x).coeFn_toLp⟩⟩

theorem outside_ae (x : State) : ⇑(Cross.Plane.embed (outside U x)) =ᵐ[vacuum] ⇑U.val * value x :=
  (outside_square U x).coeFn_toLp

theorem outside_value (x : State) :
    value (outside U x) =ᵐ[vacuum] ⇑U.val * value x :=
  (agrees _).symm.trans (outside_ae U x)

theorem outside_trials (S : Mask h) (hh : 1 ≤ h) (G : readings) :
    ∀ᵐ p ∂Split.law S, rim S hh (trial h (U.val * G.val)) p =
      U.val p.1 • rim S hh (trial h G.val) p := by
  have hp : DependsOn (⇑(U.val * G.val)) (plane 0) :=
    fun _ _ he => congrArg₂ (· * ·) (outside_depends U he) (G.property he)
  rw [Split.identify S hh hp,Split.identify S hh G.property]
  filter_upwards [Split.profile_ae S (U.val * G.val),Split.profile_ae S G.val] with p hv hw
  have he : radial S (U.val * G.val) p = U.val p.1 • radial S G.val p := by
    ext x
    change U.val (fillRegion (square h) p.1 _) * radial S G.val p x = _
    rw [exterior_fill]
    rfl
  rw [hv,hw,he,map_smul,smul_comm]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
