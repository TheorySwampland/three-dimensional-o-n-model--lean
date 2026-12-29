module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Action
import Mathlib.Tactic.Ring

/-! The translation and affine diamond actions are smooth compactly supported test families. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation Set Filter
open Projection (Inside)
open Projection.Inversion (region)
open Projection.Shift (action action_apply action_inside weighted weighted_smooth sweep region_open)
open Margin (affine affine_apply affineTest affineTest_apply affineTest_tsupport)
open ConformalFieldTheory.Ward (diamondVariation factor_derivative point_derivative
  flowFactor_zero flowPoint_zero flowPoint)
open UniqueCFT.Diamond (time realTimeVariation)
open scoped Topology ContDiff

theorem translation_tangent {F : RealTest} (hF : HasCompactSupport ⇑F) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => F (p.2 - p.1 • time)) ∧
    (∃ K : Set (Point 2), IsCompact K ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      tsupport (fun x => F (x - s • time)) ⊆ K) ∧
    ∀ x, HasDerivAt (fun s : ℝ => F (x - s • time)) (Angle.translation F x) 0 := by
  refine ⟨F.smooth'.comp (by fun_prop), ?_, ?_⟩
  · let Y (p : ℝ × Point 2) := p.2 + p.1 • (time : Point 2)
    have hY : Continuous Y := by unfold Y; fun_prop
    refine ⟨Y '' (Icc (-1 : ℝ) 1 ×ˢ tsupport ⇑F),
      (isCompact_Icc.prod hF.isCompact).image hY, ?_⟩
    intro s hs x hx
    have ht : x - s • time ∈ tsupport ⇑F :=
      tsupport_comp_subset_preimage ⇑F (continuous_id.sub continuous_const) hx
    exact ⟨(s, x - s • time), ⟨hs,ht⟩, sub_add_cancel _ _⟩
  · intro x
    have ht : HasDerivAt (fun s : ℝ => x - s • time) (-(time : Point 2)) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (time : Point 2)).const_sub x
    have hd := (F.hasFDerivAt (x - (0 : ℝ) • time)).comp_hasDerivAt 0 ht
    apply hd.congr_deriv
    rw [zero_smul, sub_zero, map_neg, Angle.translation]

private theorem action_joint_smooth (Δ : ℝ) {f : RealTest} (hf : Inside region f) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => action Δ hf p.1 p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p.2 ∈ region
  · apply (weighted_smooth Δ f hp).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (region_open.eventually_mem hp)] with q hq
    exact action_apply Δ hf q.1 hq
  · obtain ⟨K, _, hK, hreg, _, hs⟩ := sweep Δ hf (isCompact_closedBall p.1 1)
    have htime : ∀ᶠ q in 𝓝 p, q.1 ∈ Metric.closedBall p.1 1 :=
      continuous_fst.continuousAt.eventually (Metric.closedBall_mem_nhds _ one_pos)
    have hspace : ∀ᶠ q in 𝓝 p, q.2 ∈ Kᶜ :=
      continuous_snd.continuousAt.eventually (hK.isClosed.isOpen_compl.eventually_mem (fun h => hp (hreg h)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [htime,hspace] with q hq hk
    exact image_eq_zero_of_notMem_tsupport fun hm => hk ((hs q.1 hq).1 hm)

private theorem action_derivative (Δ : ℝ) {f : RealTest} (hf : Inside region f) (x : Point 2) :
    HasDerivAt (fun s => action Δ hf s x) (diamondVariation Δ f x) 0 := by
  by_cases hx : x ∈ region
  · have ha := (factor_derivative x).rpow_const (p := 3 - Δ) (Or.inl (by simp))
    have hb := (f.hasFDerivAt (flowPoint 0 x)).comp_hasDerivAt 0 (point_derivative x)
    have hw : HasDerivAt (fun s => weighted Δ f (s,x)) (diamondVariation Δ f x) 0 := by
      apply (ha.mul hb).congr_deriv
      simp only [flowFactor_zero, flowPoint_zero, Real.one_rpow, Function.comp_apply,
        map_sub, map_smul, smul_eq_mul, diamondVariation, realTimeVariation]
      ring
    exact hw.congr_of_eventuallyEq (.of_forall fun s => action_apply Δ hf s hx)
  · have hnot : x ∉ tsupport ⇑f := fun h => hx (hf.2 h)
    have hv : diamondVariation Δ f x = 0 := by
      rw [diamondVariation, realTimeVariation, image_eq_zero_of_notMem_tsupport hnot,
        fderiv_of_notMem_tsupport ℝ hnot]
      simp
    rw [hv]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact image_eq_zero_of_notMem_tsupport fun h => hx ((action_inside Δ hf s).2 h)

private theorem affine_inverse_smooth {a b : ℝ} (hab : 0 < a+b) :
    ContDiff ℝ ∞ (fun y : Point 2 => (affine a b hab).symm y) := by
  have he (y : Point 2) : (affine a b hab).symm y =
      ((a+b)/2)⁻¹ • (y - Pi.single 0 ((b-a)/2)) := by
    apply (affine a b hab).injective
    rw [Homeomorph.apply_symm_apply, affine_apply, smul_smul, mul_inv_cancel₀ (half_pos hab).ne', one_smul,
      add_comm, sub_add_cancel]
  simp_rw [he]
  fun_prop

theorem affine_tangent (Δ : ℝ) {a b : ℝ} (hab : 0 < a+b) {f : RealTest} (hf : Inside region f) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => affineTest Δ hab (action Δ hf p.1) p.2) ∧
    (∃ K : Set (Point 2), IsCompact K ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      tsupport (fun x => affineTest Δ hab (action Δ hf s) x) ⊆ K) ∧
    ∀ x, HasDerivAt (fun s => affineTest Δ hab (action Δ hf s) x)
      (Angle.generator Δ a b (affineTest Δ hab f) x) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (action_joint_smooth Δ hf).comp
      (contDiff_fst.prodMk ((affine_inverse_smooth hab).comp contDiff_snd))
    simpa only [affineTest_apply, Function.comp_apply] using
      (contDiff_const (c := ((a+b)/2)^(Δ-3))).mul h
  · obtain ⟨K, _, hK, _, _, hs⟩ := sweep Δ hf (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    refine ⟨affine a b hab '' K, hK.image (affine a b hab).continuous, fun s h => ?_⟩
    change tsupport ⇑(affineTest Δ hab (action Δ hf s)) ⊆ _
    rw [affineTest_tsupport]
    exact image_mono (hs s h).1
  · intro y
    obtain ⟨x,rfl⟩ := (affine a b hab).surjective y
    rw [Angle.generator_affine Δ hab f x]
    refine ((action_derivative Δ hf x).const_mul (((a+b)/2)^(Δ-3))).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    change affineTest Δ hab (action Δ hf s) (affine a b hab x) =
      ((a+b)/2)^(Δ-3) * action Δ hf s x
    rw [affineTest_apply, Homeomorph.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
