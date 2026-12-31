module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common reading disappears before integration. Absolute integrability follows for each actual kernel from the same pointwise bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair unitField)
open scoped Topology
open scoped Classical

variable {d η U B M L R T : ℝ} {x : Point 2} {P : LengthPair} {N : ℕ}
    {W F : Point 2 → ℝ}

def Measured (P : LengthPair) (d : ℝ) :=
  ∀ T > (0:ℝ), Measurable (constantKernel (unitField P d) T)

theorem normal_measure (hm : Measured P d) (hT : 0 < T) (U : ℝ) :
    Measurable (normalized U (T^(1/d)) (scaled P d T)) := by
  have hq := quadratic_measurable
  have hv := vacuum_measurable U
  have hk := hm T hT
  unfold normalized planePair scaled localKernel
  fun_prop

theorem normal_integral (hT : 0 < T) (U d : ℝ) (P : LengthPair) :
    sourceIntegral U (constantKernel (unitField P d)) T/T^(1/d) =
      ∫ x, normalized U (T^(1/d)) (scaled P d T) x := by
  rw [sourceIntegral_scale U T _ (rpow_pos_of_pos hT (1/d)),← integral_div]
  rfl

theorem compare_integrals {η C D : ℝ} {F G Y : Point 2 → ℝ}
    (hη : 0 < η) (hf : Measurable F) (hg : Measurable G)
    (hh : ∀ x ≠ 0, |Y x| ≤ D*majorant η x)
    (h₁ : ∀ x ≠ 0, |F x-Y x| ≤ C*majorant η x)
    (h₂ : ∀ x ≠ 0, |G x-Y x| ≤ C*majorant η x) :
    |(∫ x, F x) - ∫ x, G x| ≤ 2*C * ∫ x, majorant η x := by
  have hi := integrable_majorant hη
  have hj {Z : Point 2 → ℝ} (hz : Measurable Z)
      (hw : ∀ x ≠ 0, |Z x-Y x| ≤ C*majorant η x) : Integrable Z := by
    refine (hi.const_mul (C+D)).mono' hz.aestronglyMeasurable ?_
    filter_upwards [Measure.ae_ne volume (0:Point 2)] with x hx
    rw [Real.norm_eq_abs,add_mul]
    linarith only [hw x hx,hh x hx,abs_sub_abs_le_abs_sub (Z x) (Y x)]
  rw [← integral_sub (hj hf h₁) (hj hg h₂),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul (2*C)) ?_
  filter_upwards [Measure.ae_ne volume (0:Point 2)] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ (Y x) _).trans ?_
  rw [abs_sub_comm (Y x)]
  exact (add_le_add (h₁ _ hx) (h₂ _ hx)).trans_eq (by ring)

theorem comparison (hm : Measured P d) (hη : η ∈ Ioc 0 1)
    (hc : Central P d U η B) (hb : 1 ≤ B)
    (ha : Approx P d η N) (hn : 10 ≤ N) :
    Compared (sourceIntegral U (constantKernel (unitField P d))) d N := by
  obtain ⟨M,hM,h⟩ := ha
  refine ⟨2*(M+B+U^2) * ∫ x, majorant (η/2) x,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R hr hR
  obtain ⟨W,hw,hf⟩ := hr
  have ht {T : ℝ} (hT : 0 < T) (hL : R^N ≤ T^(1/d))
      (x : Point 2) (hx : x ≠ 0) (hs : radius x ≤ R) :=
    hc T hT ((one_le_pow₀ hR).trans hL) x hx (hs.trans
      ((by simpa using pow_le_pow_right₀ hR (show 1 ≤ N by omega) : R ≤ R^N).trans hL))
  have hi {T : ℝ} (hT : 0 < T) (hL : R^N ≤ T^(1/d)) (x : Point 2) (hx : x ≠ 0) :=
    close_integrand hη hb hR hL hn hx (hw x) (ht hT hL _ hx) (hf T hT hL _ hx)
  intro T hT ht' L hL hl'
  rw [normal_integral hT,normal_integral hL]
  refine (compare_integrals (half_pos hη.1) (normal_measure hm hT U) (normal_measure hm hL U)
    (fun x hx => flat_bound hη hb hR hx (hw x) (ht hT ht' _ hx) (hf T hT ht' _ hx)
      (by positivity)) (hi hT ht') (hi hL hl')).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
