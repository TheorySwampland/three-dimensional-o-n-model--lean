module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The loss and missing mass refer to the same annulus and to the same
free state as both measured harmonics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open NonGaussian.Qualification (amplitude)
open Relay
open Relay.Angle (evenLoss continuous_evenLoss harmonic_nonneg)

theorem moment (ht : Current.BoundedTwist) (p : ℕ) (hp : Even p) (hp' : p ≠ 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ (L : ℕ) (C : ℝ), 2 ≤ L ∧ 1 ≤ C ∧
    ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
      (8:ℝ)*d*m b ≤ 1 →
      let ν := XY.freeState b
      let D := move o (box d)
      let F := move o (box l)
      (∫ σ, evenLoss b ν D F σ ^ p ∂ν.toMeasure) ≤ (A * (((l:ℝ)/d)^2)) ^ p →
      (∫ σ, (1-fraction b ν D F σ)^p ∂ν.toMeasure) ≤
        (B * (amplitude ν d / amplitude ν l)) ^ p →
      (∫ σ, error b ν D F (signal b ν D F) σ ^ p ∂ν.toMeasure) ≤
        (C * cost ν l d)^p := by
  obtain ⟨K,P,hK,hP,hq⟩ := Wired.rates ht
  obtain ⟨L,hL,hsep⟩ := Probe.separated ht hK
  obtain ⟨H,_,hlo⟩ := Probe.first_lower ht
  obtain ⟨α,C,_,_,hC,hr⟩ := Power.rows_of_current ht
  let W := factor (A*C^3) B H P
  refine ⟨L,max 1 W,hL,le_max_left ..,?_⟩
  intro b o l d hl hld hm ν D F he hf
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
  have hb := (Length.in_band b.property).1.le
  have hν := XY.freeState_free hb
  have hw₀ : 0 ≤ w := harmonic_nonneg hb ν hc 2
  have he' : (∫ σ, evenLoss b ν D F σ ^ p ∂ν.toMeasure) ≤
      (A*C^3 * cost ν l d)^p := by
    refine he.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (cost_scale row hl hd) hA
  have h₁ := mul_nonneg (mul_nonneg hA (by positivity : 0 ≤ C^3)) (cost_pos b l d).le
  have h₂ := mul_nonneg hB (div_pos (row.free.amplitude_pos d) (row.free.amplitude_pos l)).le
  have hg : Continuous fun σ => 1 - fraction b ν D F σ :=
    continuous_const.sub (continuous_fraction _ _ _ _)
  have hg' := Relay.Angle.fixed_of_quarter hb (Relay.Angle.Invariant.full hν F)
    (inRegion_of_gibbs (free_isGibbs hν) D) hc ht₀ hs (Quarter.full hb hc hν)
  refine (integral_three_power ν.toMeasure (a := 24) (b := 48 * (w / t ^ 2))
    (c := 480 * w ^ 2) hp hp' (continuous_evenLoss _ _ _ _) hg (by norm_num)
    (by positivity) (by positivity) h₁ h₂ (fun _ => loss_nonneg _ _ _) hg' he' hf).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ p
  exact (total_cost b hd ht₀ hw₀ hP.le hB hu hsecond (A*C^3)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (cost_pos b l d).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel
end
