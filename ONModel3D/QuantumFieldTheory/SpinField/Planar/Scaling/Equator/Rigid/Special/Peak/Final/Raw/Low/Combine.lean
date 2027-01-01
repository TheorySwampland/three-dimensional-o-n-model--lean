module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Integrate a uniform bound for differences with neighboring
curvatures, first over centers, and then over the time parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

open Equator.Quiet.Profile.Insertion (cut cut_smooth cut_compact)

variable {d' : Data}

def normalized (d : Data) (u R : ℝ) (y : Point 2) := d.slice R u y / d.s

theorem normalized_integral (d : Data) (u R : ℝ) :
    (∫ x, normalized d u R x) = (∫ x, d.slice R u x) / d.s := by
  simp only [normalized,div_eq_mul_inv,integral_mul_const]

theorem local_eq (d : Data) (u R : ℝ) (x : Point 2) :
    localRead d u R x = ∫ v, cut (1/32) v * normalized d u R (x + side R • v) := by
  simp only [localRead,portion,normalized]

theorem localized_integrable (e : d.Valid) (hu : 0 ≤ u) (x : Point 2) :
    Integrable (fun v => cut (1/32) v * normalized d u R (x + side R • v)) := by
  have hc : Continuous (normalized d u R) := (Data.slice_continuous e hu).div_const _
  exact (((cut_smooth _).continuous).mul (hc.comp (continuous_const.add
    (continuous_id.const_smul (side R))))).integrable_of_hasCompactSupport
      (cut_compact (by norm_num : (0:ℝ) < 1/32)).mul_right

theorem normalized_support (hr : 0 < R) (x : Point 2) (hx : normalized d u R x ≠ 0) :
    ‖x‖ ∈ Icc (R/10) (10*R) := by
  refine Angular.shell_location hr ?_
  intro h
  exact hx (by rw [normalized,Data.slice,h,zero_mul,zero_div])

def LocalBound (d d' : Data) (R E : ℝ) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ x : Point 2, ‖x‖ ∈ Icc (R/20) (20*R) →
    |localRead d u R x-localRead d' u R x| ≤ E

theorem combine :
    ∃ C ≥ (1:ℝ), ∀ {d d' : Data} {R E : ℝ}, d.Valid → d'.Valid →
      0 < R → 0 ≤ E → LocalBound d d' R E →
      |d.band R/d.s - d'.band R/d'.s| ≤ C*R^3*E := by
  obtain ⟨C,hC,h⟩ := uniform_cover
  refine ⟨C,hC,?_⟩
  intro d d' R E e e' hr he hE
  have ha : 0 < side R := by unfold side; positivity
  have hs : side R ≤ R/1000 := by
    rw [side,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hr,sq_nonneg R]
  have hi (d : Data) (f : d.Valid) :
      IntervalIntegrable (fun u => (∫ x, d.slice R u x) * d.s⁻¹) volume 0 1 :=
    ((Data.continuous_spatial f hr).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [Data.band,Data.band,div_eq_mul_inv,div_eq_mul_inv,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub (hi _ e) (hi _ e'),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*R^3*E) ?_).trans ?_
  · intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hc (d : Data) (f : d.Valid) : Continuous (normalized d u R) :=
      (Data.slice_continuous f hu.1.le).div_const _
    have ht (d : Data) (f : d.Valid) : Integrable (normalized d u R) :=
      ((Data.slice_continuous f hu.1.le).integrable_of_hasCompactSupport
        (Data.slice_compact hr u)).div_const d.s
    rw [Real.norm_eq_abs,← div_eq_mul_inv,← div_eq_mul_inv,
      ← normalized_integral,← normalized_integral,← integral_sub (ht _ e) (ht _ e')]
    refine h _ _ _ ha hs he _ ((hc _ e).sub (hc _ e')) ?_ ?_
    · intro x hx
      by_cases hp : normalized d u R x = 0
      · exact normalized_support hr x (show normalized d' u R x ≠ 0 from
          fun hz => hx (by rw [hp,hz,sub_zero]))
      exact normalized_support hr x hp
    intro x hx
    simp only [mul_sub,integral_sub (localized_integrable e hu.1.le x)
      (localized_integrable e' hu.1.le x),← local_eq]
    exact hE _ ⟨hu.1.le,hu.2⟩ _ hx
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
