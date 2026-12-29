module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.High.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enlarge both endpoint windows before using the cell moment
estimate. A fixed price covers the window normalizer and all seven
clock factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.Calm
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture
open scoped ENNReal Classical

variable (b : Length.Band) {V : Annulus} {N j k v : ℕ} {τ : ℝ}
local notation "ν" => XY.freeState b
local notation "G" => Clock.graph b N

open Long.Cone.Order
open Prediction (observedSites)

open Relative.Probe (base frame frame_inside frame_outside)

open Trace.Convert (panelRate panelRate_pos unit_le clock_le)

def extra (V : Annulus) : ℕ := Chosen.depth V + 5

theorem level_eq (V : Annulus) (j : ℕ) : level V j = j + extra V := by
  unfold level extra
  omega

theorem room (V : Annulus) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2^(level V j) ≤ N ∧ (V.C+2)*2^j ≤ N ∧
      Relative.block (corner V j) (level V j) ⊆ box N := by
  filter_upwards [eventually_ge_atTop (2^(level V j)),eventually_ge_atTop ((V.C+2)*2^j),
    eventually_ge_atTop (16*2^(j+Chosen.depth V))] with N hN hR hF
  refine ⟨hN,hR,fun x hx => ?_⟩
  have hx' := frame_outside _ _ (show x ∈ frame 0 (j+Chosen.depth V) from hx)
  rw [Prediction.mem_region,sub_zero] at hx'
  exact Chosen.box_in hF hx'

theorem whole_enlarge (j d : ℕ) {X : Reading ↥(box N)} (hX : Measurable X) :
    Delay.whole b j N X ≤ ENNReal.ofReal (panelRate d) * Delay.whole b (j+d) N X := by
  unfold Delay.whole
  rw [← mul_assoc,← ENNReal.ofReal_mul (panelRate_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (unit_le b j d)) ?_
  rw [final_law _ hX,final_law _ hX]
  have hs (x : ↥(box N)) : Chosen.ends j x ≤ Chosen.ends (j+d) x := by
    unfold Chosen.ends Chosen.weight
    split
    · rename_i hx
      rw [ite_eq_left (Chosen.box_in (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_add_right j d)) hx)]
    exact zero_le
  exact Finset.sum_le_sum fun x _ => mul_le_mul' (hs x)
    (Finset.sum_le_sum fun y _ => mul_le_mul' (hs y) le_rfl)

def toll (d : ℕ) (U : ℝ) := panelRate d * U * (((2:ℝ)^d)^3)^7

theorem toll_pos (d : ℕ) {U : ℝ} (hU : 0 < U) : 0 < toll d U := by
  have := panelRate_pos d
  unfold toll
  positivity

private theorem enlarge_estimate {n : ℕ} {U : ℝ} (hU : 0 < U)
    {X : Reading ↥(box N)} (hX : Measurable X)
    (h : Delay.whole b (j+v) N X ≤
      ENNReal.ofReal (U * clock ν (j+v)^7 / ((2:ℝ)^n))) :
    Delay.whole b j N X ≤ ENNReal.ofReal (toll v U * clock ν j ^ 7 / ((2:ℝ)^n)) := by
  refine (whole_enlarge b j v hX).trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_mul (panelRate_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp := Clock.clock_pos b (j+v)
  have hd := panelRate_pos v
  calc
    _ ≤ panelRate v * (U * (((2:ℝ)^v)^3 * clock ν j)^7 / (2:ℝ)^n) := by
      gcongr
      exact clock_le b j v
    _ = _ := by unfold toll; ring

theorem moments (hb : Bounds) :
    ∃ U > (0:ℝ), ∀ b : Length.Band, ∀ V : Annulus, ∀ j k : ℕ, k ≤ j →
      (2:ℝ)^(level V j) * Thermal.m b ≤ 1 → ∀ᶠ N in atTop,
        (V.C+2)*2^j ≤ N ∧
        Delay.whole b j N (fun r => thin V N j k r ^ 7) ≤
          ENNReal.ofReal (toll (extra V) U * clock (XY.freeState b) j ^ 7 / (2:ℝ)^k) ∧
        Delay.whole b j N (fun r => full V N j r ^ 7) ≤
          ENNReal.ofReal (toll (extra V) U * clock (XY.freeState b) j ^ 7) := by
  obtain ⟨U,hU,hh⟩ := Power.menu hb (m := 7) le_rfl (by decide)
  refine ⟨U,hU,?_⟩
  intro τ V j k hk hv
  filter_upwards [room V j] with N hN
  have hp := hh τ _ hv N hN.1
  have hm : Measurable fun r => thin V N j k r ^ 7 := (measurable_cellMax ..).pow_const _
  have hm' : Measurable fun r => full V N j r ^ 7 := (measurable_cellMax ..).pow_const _
  have hi := hp (j-k) (5+(k+Chosen.depth V)) (by unfold level; omega) _ hN.2.2
  have hf := hp (level V j) 0 (Nat.add_zero _) _ hN.2.2
  rw [level_eq] at hi hf
  refine ⟨hN.2.1,enlarge_estimate τ hU hm ?_,?_⟩
  · refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [show 7-6 = (1:ℕ) by decide,pow_one]
    have h := Clock.clock_pos τ (j+extra V)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega))
  simpa only [pow_zero,one_pow,div_one] using
    enlarge_estimate τ hU hm' (n := 0) (v := extra V) (by
      simpa only [full,level_eq V j,pow_zero,one_pow,div_one] using hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
