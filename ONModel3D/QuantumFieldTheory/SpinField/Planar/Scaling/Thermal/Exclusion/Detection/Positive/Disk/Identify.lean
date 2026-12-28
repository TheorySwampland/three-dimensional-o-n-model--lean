module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Raw

/-! Identify the fiber representation of every continuous plane
reading by testing first on the exterior product algebra. -/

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

namespace Split

open Cross.Plane (State)

variable (S : Mask h)

theorem trial_product (U : Exterior h) (f : Test (Patch h)) :
    trial h (product U f) = project0 (vector U f) := by
  refine congrArg project0 (ContinuousMap.ext fun σ => ?_)
  change weight h σ * product U f σ = vector U f σ
  rw [vector_apply,mul_comm]

theorem radial_product (U : Exterior h) (f : Test (Patch h)) (p : Base S) :
    radial S (product U f) p = U.val p.1 • slice S f p.2 := by
  ext x
  let y := (separate S).symm (p.2,x)
  have he : coord h (fillRegion (square h) p.1 y) = y := by
    funext i
    change fillRegion (square h) p.1 y i.val = _
    rw [fillRegion,dite_eq_left i.property]
  change U.val (fillRegion (square h) p.1 y) *
    f (coord h (fillRegion (square h) p.1 y)) = U.val p.1 * f y
  rw [exterior_fill,he]

theorem profile_product (U : Exterior h) (f : Test (Patch h)) :
    profile S (product U f) = packet S U (lift f) := by
  have hm : MeasurePreserving Prod.snd (law S) (prior (Rim S)) := measurePreserving_snd
  apply Lp.ext
  filter_upwards [profile_ae S (product U f),packet_ae S U (lift f),
    hm.quasiMeasurePreserving.ae (split_lift_ae S f)] with p hx hy he
  change split S (lift f) p.2 = lift (slice S f p.2) at he
  rw [hx,hy,he,radial_product,map_smul,smul_smul]
  rfl

theorem identify (hh : 1 ≤ h) {F : Observable} (hf : DependsOn F (plane 0)) :
    rim S hh (trial h F) = profile S F := by
  let A := (rim S hh).toContinuousLinearMap.comp (trial h) - profile S
  have ha (U : Exterior h) (f : Test (Patch h)) : A (product U f) = 0 := by
    change rim S hh (trial h (product U f)) - profile S (product U f) = 0
    rw [trial_product,← attach_lift hh,rim_attach,profile_product,sub_self]
  refine sub_eq_zero.mp (ext_inner_left ℝ fun z => ?_)
  change ⟪z,A F⟫_ℝ = _
  rw [inner_zero_right]
  exact separates ((innerSL ℝ z).comp A)
    (h := h) (fun U f => by rw [ContinuousLinearMap.comp_apply,ha,map_zero]) F hf

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
