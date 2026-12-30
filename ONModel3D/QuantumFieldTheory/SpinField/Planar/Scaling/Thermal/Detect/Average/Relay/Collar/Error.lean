module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine the two finite-volume estimates at their common temperature.
The predictor and the two harmonics use the full free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss continuous_evenLoss harmonic_nonneg)
open Infrared.Panel.White Infrared.Panel.White.Kernel

theorem error_finite (ht : Current.BoundedTwist) (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ (L : ℕ) (C : ℝ), 2 ≤ L ∧ 1 ≤ C ∧
    ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
      (8:ℝ)*d*m b ≤ 1 → ∀ {Λ : Finset Site}, move o (box (128*d)) ⊆ Λ →
      ∀ ξ : SpinConfiguration 2,
      let ν := XY.freeState b
      let D := move o (box d)
      let F := move o (box l)
      (∫ σ, error b ν D F (signal b ν D F) σ ^ p ∂(volumeLaw b Λ 0 ξ).toMeasure) ≤
        (C * cost ν l d)^p := by
  have hp₀ := Nat.one_le_iff_ne_zero.mpr hp'
  obtain ⟨A,hA,ha⟩ := square_finite ht p hp₀
  obtain ⟨B,hB,hb⟩ := deficit_finite ht p hp₀
  obtain ⟨K,P,hK,hP,hq⟩ := Infrared.Panel.White.Wired.rates ht
  obtain ⟨L,hL,hsep⟩ := Probe.separated ht hK
  obtain ⟨H,_,hlo⟩ := Probe.first_lower ht
  obtain ⟨α,C,_,_,hC,hr⟩ := Power.rows_of_current ht
  let W := factor (A*C^3) B H P
  refine ⟨L,max 1 W,hL,le_max_left ..,?_⟩
  intro b o l d hl hld hm Λ hΛ ξ ν D F
  have hw : (d:ℝ)*m b ≤ 1 := by linarith only [hm]
  have hd := (Nat.le_mul_of_pos_left l (show 0 < L by omega)).trans hld
  have row := hr b b.property d hw
  obtain ⟨hfirst,hsecond⟩ := hq b o l d hl hd hw ν
  let t := harmonic b ν D F 1
  let w := harmonic b ν D F 2
  have hs : t ≤ 1/16 := by
    have h₁ : 4*t ≤ 1/16 := hfirst.trans (hsep b l d hl hld hw)
    linarith only [h₁]
  have ht₀ : 0 < t := Probe.positive ht b o l d hl hd hm
  have hu := hlo b o l d hl hd hm (hs.trans (by norm_num))
  have hc := cube_inside o hd
  have hβ := (Length.in_band b.property).1.le
  have hν := XY.freeState_free hβ
  have hw₀ : 0 ≤ w := harmonic_nonneg hβ ν hc 2
  have he : (∫ σ, evenLoss b ν D F σ ^ p ∂(volumeLaw b Λ 0 ξ).toMeasure) ≤
      (A*C^3 * cost ν l d)^p := by
    refine (ha b o l d hl hd hΛ ξ).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (cost_scale row hl hd) (zero_le_one.trans hA)
  have h₁ := mul_nonneg (mul_nonneg (zero_le_one.trans hA) (by positivity : 0 ≤ C^3))
    (cost_pos b l d).le
  have h₂ := mul_nonneg (zero_le_one.trans hB)
    (div_pos (row.free.amplitude_pos d) (row.free.amplitude_pos l)).le
  have hg : Continuous fun σ => 1 - fraction b ν D F σ :=
    continuous_const.sub (continuous_fraction _ _ _ _)
  have hg' := Relay.Angle.fixed_of_quarter hβ (Relay.Angle.Invariant.full hν F)
    (inRegion_of_gibbs (free_isGibbs hν) D) hc ht₀ hs (Quarter.full hβ hc hν)
  refine (integral_three_power (volumeLaw b Λ 0 ξ).toMeasure (a := 24) (b := 48 * (w / t ^ 2))
    (c := 480 * w ^ 2) hp hp' (continuous_evenLoss _ _ _ _) hg (by norm_num)
    (by positivity) (by positivity) h₁ h₂ (fun _ => loss_nonneg _ _ _) hg' he
    (hb b o l d hl hd hm hΛ ξ)).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ p
  exact (total_cost b hd ht₀ hw₀ hP.le (zero_le_one.trans hB) hu hsecond (A*C^3)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (cost_pos b l d).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
