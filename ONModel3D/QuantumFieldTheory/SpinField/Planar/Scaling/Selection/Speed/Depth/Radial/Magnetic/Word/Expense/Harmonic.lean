module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In every exterior configuration the odd part of the inner density is dominated by the same density times the first wired harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay
open Recovery.Layer.Match (inside inside_read wall)
open Selection.Observation.Estimate.Single (wall_rotate)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : State} {A D : Finset Site} {X : Observable}

private theorem scalar {g t v c e z : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hs : t ≤ 1/8) (hv : v ≤ t^2) (hz : |z| ≤ g*t)
    (hc : |c - g - 2*z| ≤ 4*g*v) (he : |g-e| ≤ 4*g*v) :
    |c-e| ≤ 8*t*c := by
  have hv' : g*v ≤ (g*t)/8 := by
    have h : v ≤ t/8 := by nlinarith only [hv,mul_le_mul_of_nonneg_left hs ht]
    exact (mul_le_mul_of_nonneg_left h hg).trans_eq (by ring)
  have hl : g ≤ 2*c := by
    linarith only [hv',(abs_le.mp hc).1,(abs_le.mp hz).1,
      mul_le_mul_of_nonneg_left hs hg,hg]
  have hm := mul_le_mul_of_nonneg_left hl ht
  have h₁ := mul_nonneg hg ht
  apply abs_le.mpr
  constructor <;> linarith only [hv',hm,h₁,(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem channel_charge (ha : A ⊆ D) (ht : harmonic betaChi ν D A 1 ≤ 1/8)
    (σ : Ω) (x : Pattern 2 A) :
    |channel betaChi ν D A σ x - Angle.signAverage betaChi ν D A σ x| ≤
      8 * harmonic betaChi ν D A 1 * channel betaChi ν D A σ x := by
  have he := Angle.remainder betaChi_pos.le ν ha ht σ x 1
  rw [turn_one,Circle.coe_one,mul_one,Angle.real_mode] at he
  exact scalar (ground_pos _ _ _ _ _ _).le (Angle.harmonic_nonneg betaChi_pos.le ν ha 1)
    ht (Angle.second_le betaChi_pos.le ν ha) (Angle.real_le betaChi_pos.le ν ha σ x 1)
    he (Angle.signAverage_tail betaChi_pos.le ν ha ht σ x)

private theorem reversed_wall (hx : Measurable X)
    (ho : ∀ σ, X (turn (-1) σ) = -X σ) (D : Finset Site) (σ : Ω) :
    wall betaChi D X (turn (-1) σ) = -wall betaChi D X σ := by
  rw [turn_rotate,wall_rotate hx]
  simp_rw [← turn_rotate,ho]
  rw [integral_neg]
  rfl

set_option maxHeartbeats 1000000 in
theorem odd_update (hν : ResamplesWindow betaChi A ν) (ha : A ⊆ D)
    (hx : IsBoundedObservable X) (hd : DependsOn X (A : Set Site))
    (ho : ∀ σ, X (turn (-1) σ) = -X σ)
    (ht : harmonic betaChi ν D A 1 ≤ 1/8) (σ : Ω) :
    |gibbsAverage D X σ| ≤ 8 * harmonic betaChi ν D A 1 *
      gibbsAverage D (fun τ => |X τ|) σ := by
  let f := Recovery.Layer.Match.inside A X
  have hf : Measurable f := hx.1.comp (continuous_fill A XY.aligned).measurable
  have hi (τ : Ω) : Integrable (fun x => f x * channel betaChi ν D A τ x) (base ν A) := by
    obtain ⟨M,hM⟩ := hx.2
    exact ((continuous_channel betaChi ν D A τ).integrable_of_hasCompactSupport
      (.of_compactSpace _)).bdd_mul hf.aestronglyMeasurable (c := M)
        (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hM _))
  have hw (τ : Ω) : (∫ x, f x * channel betaChi ν D A τ x ∂base ν A) =
      wall betaChi D X τ := by
    rw [Chain.Scale.Report.Gain.channel_integral hν ha τ hf]
    exact integral_congr_ae (.of_forall (inside_read hd))
  have hz : (∫ x, f x * (channel betaChi ν D A σ x - Angle.signAverage betaChi ν D A σ x)
      ∂base ν A) = gibbsAverage D X σ := by
    simp only [Angle.signAverage,mul_sub,← mul_div_assoc,mul_add]
    have hm : Integrable (fun x => (f x * channel betaChi ν D A σ x +
        f x * channel betaChi ν D A (turn (-1) σ) x) / 2) (base ν A) :=
      ((hi σ).add (hi (turn (-1) σ))).div_const 2
    rw [integral_sub (hi σ) hm,integral_div,integral_add (hi σ) (hi (turn (-1) σ)),
      hw,hw,reversed_wall hx.1 ho,add_neg_cancel,zero_div,sub_zero]
    rfl
  have hh : (∫ x, |f x| * channel betaChi ν D A σ x ∂base ν A) =
      gibbsAverage D (fun τ => |X τ|) σ := by
    rw [Chain.Scale.Report.Gain.channel_integral hν ha σ hf.abs]
    exact integral_congr_ae (.of_forall fun τ => congrArg abs (inside_read hd τ))
  have hu : Integrable (fun x => |f x| * channel betaChi ν D A σ x) (base ν A) := by
    refine (hi σ).abs.congr (.of_forall fun x => ?_)
    exact (abs_mul ..).trans (by rw [abs_of_pos (channel_pos ..)])
  rw [← hz,← hh,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hu.const_mul _) (.of_forall fun x => ?_))
  dsimp only
  rw [abs_mul,mul_left_comm (8 * _)]
  exact mul_le_mul_of_nonneg_left (channel_charge ha ht σ x) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
