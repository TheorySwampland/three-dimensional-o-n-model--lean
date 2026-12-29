module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Integrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Circle
public import UniqueCFT.Entropy.Loop.Fillet.FluxBound
import Mathlib.Tactic.Linarith

/-! The isolated and joined profiles each give an integrable flux on
the whole strip. The joined pressure is needed only at interior splits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real MeasureTheory Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Fillet
open Shoulder.Corner (leftReading)

variable {S : Finset Sweep.Site → ℝ} {M r X s L t : ℝ}

theorem radial_flux (hi : UnitForce S (1/2)) (hs : 0 < s) (hL : L ∈ Ioc 0 (1/2)) :
    IntegrableOn (flux S (fun u => corner u L) (fun u => radial u L) s) (Iio 0) ∧
      (∫ x in Iio 0, flux S (fun u => corner u L) (fun u => radial u L) s x) =
        radiusWork s L (leftReading S s L) ∧
      (∫ x in Iio 0, |flux S (fun u => corner u L) (fun u => radial u L) s x|) ≤
        tan (L/2) * (stripCeiling S / 2 * (1-cos L)) := by
  obtain ⟨hj,hj',hn⟩ := hi s hs L hL
  have ha : (∫ y in Ioi 0, |leftReading S s L y|) =
      stripCeiling S / 2 * (1-cos L) := by
    refine Eq.trans (integral_congr_ae ?_) hj'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact abs_of_nonneg (hn y hy)
  obtain ⟨hv,hw,hu⟩ := radial_slice hs hL (corner_reading S hs hL) hj
  rw [ha] at hu
  simp only [flux_eq_observe]
  exact ⟨hv,hw,hu⟩

theorem speed_flux (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (hX : r ≤ X)
    (hL : L ∈ Ioc 0 (1/4)) (ht : t ∈ Ioo 0 L) :
    IntegrableOn (flux S (track r X L) (speed r X L) t) (Iio 0) ∧
      (∫ x in Iio 0, flux S (track r X L) (speed r X L) t x) =
        (X-r) * (stripCeiling S / 2 * (1-cos (L-t)) + Same.force S r X (L-t) t) ∧
      (∫ x in Iio 0, |flux S (track r X L) (speed r X L) t x|) ≤
        (X-r) * (|stripCeiling S| + Radial.equalForce S (log r) (1/4) (1/4)) := by
  have ha : 0 < L-t := sub_pos.mpr ht.2
  have hLa : L ∈ Ioc 0 (1/2) := ⟨hL.1,by linarith only [hL.2]⟩
  have hab : L-t+t ≤ 1/4 := by rw [sub_add_cancel]; exact hL.2
  obtain ⟨hj,hj',hb⟩ := Same.charge hs hf hi hr hX ha ht.1 hab
    (Same.circle hf hr ha ht.1 (by linarith only [hab]))
  obtain ⟨hv,hw,hu⟩ := speed_slice hr hX hLa ht (track_reading S hr hX hLa ht) hj
  rw [hj'] at hw
  simp only [flux_eq_observe]
  exact ⟨hv,hw,hu.le.trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hX))⟩

theorem radial_integrable (hi : UnitForce S (1/2)) (hr : 0 < r)
    (hL : L ∈ Ioc 0 (1/2)) (hm : Measurable (Function.uncurry (fun u => corner u L)))
    (hv : Measurable (Function.uncurry (fun u => radial u L))) :
    Integrable (Function.uncurry (flux S (fun u => corner u L) (fun u => radial u L)))
      ((volume.restrict (Ioc r X)).prod (volume.restrict (Iio 0))) := by
  refine integrable_flux_of_uniform (B := tan (L/2) * (stripCeiling S / 2 * (1-cos L)))
    (measurable_full_flux S hm hv) fun s hs => ?_
  obtain ⟨hj,_,hb⟩ := radial_flux hi (hr.trans hs.1) hL
  exact ⟨hj,hb⟩

theorem speed_integrable (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : UnitForce S (1/2)) (hr : 0 < r) (hX : r ≤ X)
    (hL : L ∈ Ioc 0 (1/4)) (hm : Measurable (Function.uncurry (track r X L)))
    (hv : Measurable (Function.uncurry (speed r X L))) :
    Integrable (Function.uncurry (flux S (track r X L) (speed r X L)))
      ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Iio 0))) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hF := measurable_full_flux S hm hv
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun t ht => (speed_flux hs hf hi hr hX hL ht).1,?_⟩
  refine Integrable.of_bound (hF.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
    ((X-r) * (|stripCeiling S| + Radial.equalForce S (log r) (1/4) (1/4))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Function.uncurry,Real.norm_eq_abs]
  exact (speed_flux hs hf hi hr hX hL ht).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
