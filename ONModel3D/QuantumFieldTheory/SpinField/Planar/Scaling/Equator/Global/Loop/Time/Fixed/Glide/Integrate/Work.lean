module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Integrate.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Equate the two sweeps with the same endpoints and cancel their flat
strip contributions. The remaining work is the integral of the angular cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real MeasureTheory Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet
open Shoulder.Corner (leftReading)

variable {S : Finset Sweep.Site → ℝ} {M K r X s L : ℝ}

private theorem radial_work (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < s) (hL : L ∈ Ioc 0 (1/2)) :
    radiusWork s L (leftReading S s L) =
      stripCeiling S / 2 * (L-sin L) + ∫ v in 0..L, Radial.cut S s L v := by
  obtain ⟨hj,he,_⟩ := hi s hr L hL
  change IntegrableOn (leftReading S s L) (Ioi 0) at hj
  change (∫ y in Ioi 0, leftReading S s L y) = stripCeiling S / 2 * (1-cos L) at he
  have ht : tan (L/2)*(1+cos L) = sin L := by
    rw [cos_half_ratio hL,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
    field_simp
    ring
  rw [radiusWork_split hr hL hj,he,Radial.cut_total hs hf hi hr hL,
    intervalIntegral.integral_of_le hL.1.le]
  simp only [leftReading,Radial.Arc.p]
  have ht' := congrArg (fun z => stripCeiling S / 2 * z) ht
  linear_combination -ht'

private theorem angle_work (S : Finset Sweep.Site → ℝ) {L : ℝ} :
    (∫ t in 0..L, stripCeiling S / 2 * (1-cos (L-t))) = stripCeiling S / 2 * (L-sin L) := by
  have hc : Continuous (fun t => cos (L-t)) := continuous_cos.comp
    (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun t => cos t) L,sub_self,sub_zero,integral_cos]
  simp

theorem slide_integral (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc 0 (1/4)) :
    (X-r) * (∫ t in 0..L, Same.force S r X (L-t) t) =
      ∫ s in r..X, ∫ v in 0..L, Radial.cut S s L v := by
  have hLa : L ∈ Ioc 0 (1/2) := ⟨hL.1,by linarith only [hL.2]⟩
  have hc := corner_path hr hX hLa
  have ht := track_path hr hX hLa
  have hp := radial_integrable (X := X) hi hr hLa hc.toPath.measurable (measurable_radial L)
  have hq := speed_integrable hs hf hi hr hX hL ht.toPath.measurable (measurable_speed r X L)
  obtain ⟨hk,hkR⟩ := ray_bounds (hr.trans_le hX).le hLa
  have hw := Platform.compare hc ht (track_first r X L).symm (track_last hr hX hLa).symm
    hs.submod hs.translate hs.site he hK hh (hr.trans_le hX) hk hkR
    (measurable_radial L) (fun s hs' => corner_deriv (hr.trans hs'.1) hLa)
    ⟨1,fun _ _ => radial_bounds hLa⟩ hp (measurable_speed r X L)
    (fun _ ht' => track_deriv hr hX hLa ht')
    ⟨X-r,fun _ ht' => speed_bounds hX hLa (Ioo_subset_Icc_self ht')⟩ hq
  let C := stripCeiling S / 2 * (L-sin L)
  have hC : (∫ s in Ioc r X, C) = (X-r)*C := by
    rw [← intervalIntegral.integral_of_le hX,intervalIntegral.integral_const,smul_eq_mul]
  have hpi : IntegrableOn (fun s => ∫ x in Iio 0,
      flux S (fun u => corner u L) (fun u => radial u L) s x) (Ioc r X) :=
    hp.integral_prod_left
  have hrad : work S (fun s => corner s L) (fun s => radial s L) r X - (X-r)*C =
      ∫ s in r..X, ∫ v in 0..L, Radial.cut S s L v := by
    rw [work,intervalIntegral.integral_of_le hX,← hC,
      ← integral_sub hpi (integrable_const C)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs'
    dsimp only
    rw [(radial_flux hi (hr.trans hs'.1) hLa).2.1,radial_work hs hf hi (hr.trans hs'.1) hLa]
    exact add_sub_cancel_left C _
  let G (t : ℝ) := stripCeiling S / 2 * (1-cos (L-t))
  let F (t : ℝ) := Same.force S r X (L-t) t
  have hiG : IntervalIntegrable G volume 0 L := by
    have hG : Continuous G := by unfold G; fun_prop
    exact hG.intervalIntegrable _ _
  have hiF : IntervalIntegrable F volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.1.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    have hm : Measurable F := Same.measurable_force S measurable_const measurable_const
      (measurable_const.sub measurable_id') measurable_id'
    refine Integrable.of_bound hm.aestronglyMeasurable (Radial.equalForce S (log r) (1/4) (1/4)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    rw [Real.norm_eq_abs]
    exact Same.force_bound hs hf hi hr hX (sub_pos.mpr ht'.2) ht'.1 (by rw [sub_add_cancel]; exact hL.2)
  have htrack : work S (track r X L) (speed r X L) 0 L =
      (X-r) * (C + ∫ t in 0..L, F t) := calc
    _ = ∫ t in 0..L, (X-r) * (G t + F t) := by
      rw [work,intervalIntegral.integral_of_le hL.1.le,integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht' => (speed_flux hs hf hi hr hX hL ht').2.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hiG hiF]
      simp only [G,C,angle_work]
  rw [← hrad,hw,htrack]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
