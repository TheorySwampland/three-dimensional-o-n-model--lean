module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Geometry

/-! The positive background in xy-cft/endpoint/fusion.md (4). The
three cubes are fixed independently, so the retained four-point term
can be averaged in its own two near endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open Filter NonGaussian

theorem patchBound_at {ν : State} (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) :
    PatchBoundAt ρ ν := by
  intro C hC
  obtain ⟨K,hK,ho⟩ := Triple.outer_at ρ hν C hC
  have hc := zero_lt_one.trans_le hC
  have hk := zero_lt_one.trans_le hK
  have hf := NearLeg.factor_pos
  obtain ⟨d,hd,hg⟩ := Patch.gain_at ρ hν hC
    (show 0 < K^2 * (3 * NearLeg.factor + 1) by positivity)
  obtain ⟨δ,hδ,hw⟩ := Patch.boxes d hd
  obtain ⟨b,hb,hl⟩ := Patch.charge_lower_at ρ hν hC
  let D := K^2 * ((2:ℝ)^d)^ρ.val * C
  refine ⟨δ, b/4, D/4, hδ, by positivity, by unfold D; positivity, ?_⟩
  filter_upwards [ho, eventually_ge_atTop d] with i hi hi' j hij h
  obtain ⟨U,V,Y,hU,hV,hY,hsets⟩ := hw i hi'
  refine ⟨U,V,Y,hU,hV,hY,fun u hu v hv => ?_⟩
  obtain ⟨ha,huv,hy⟩ := hsets u hu v hv
  refine ⟨ha,fun y hym => ?_⟩
  have hfar := Triple.remote hij (Critical.Cut.box_subset
    (show 2^i ≤ 5*2^i/2 by omega) (ha.near hym))
  have hout := hi j hij h
  obtain ⟨hyv,hvy⟩ := hy y hym
  have h₁ := Patch.background_at ρ hν hK hout (Triple.remote hij ha.left) hfar huv
    (hg i hi' h.inner _ hyv)
  have h₂ := Patch.error_at ρ hν hK hout h hij hi' hfar hvy
  have h₃ := hl j (by omega) h.charge y hfar
  have hs := Patch.exchange hν (A_pos hν (by positivity)).le h₃ h₁ h₂
  unfold D
  convert hs using 1 <;> ring

theorem patchBound {ν : State} (hν : IsFreeBoundaryState betaChi ν) : PatchBound ν := by
  intro C hC
  obtain ⟨δ,c,D,hδ,hc,hD,hh⟩ := patchBound_at Slope.base hν C hC
  refine ⟨δ,c,D,hδ,hc,hD,?_⟩
  filter_upwards [hh] with i hi j hij hg
  exact hi j hij hg.at_base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
