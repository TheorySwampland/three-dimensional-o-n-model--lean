module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu.Mixed.Compare
public import Mathlib.Tactic.Linarith

/-! An odd moment above twice the requested degree pays for half a dyadic power on the maximum factor. The remaining occupation factors are all on the coarse block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

open NonGaussian.Long.Cone.Order
open NonGaussian.Long.Cone.Calm (cellMax measurable_cellMax)
open Prediction (observedSites)
open Relative (block)

variable {v N i n m p : ℕ} {τ : Length.Band}
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N


private theorem block_power (h : Bounds) (hm : 7 ≤ m) (ho : Odd m) :
    ∃ V > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ N : ℕ, 2^v ≤ N → ∀ o : Site, block o v ⊆ box N →
      Delay.whole τ v N (fun s => ENNReal.ofReal (Marked.stay
        (observedSites (box N) (block o v)) s) ^ m) ≤
        ENNReal.ofReal (V * clock (XY.freeState τ) v ^ m) := by
  obtain ⟨V,hV,hc⟩ := panel h hm ho
  refine ⟨V,hV,fun τ v hv N hN o hb => le_trans ?_ (hc τ v hv N hN o hb)⟩
  unfold Delay.whole
  apply mul_le_mul_right
  refine final_mono _ zero_le_one fun s _ hs => ?_
  have hn : 0 ≤ Marked.stay (observedSites (box N) (block o v)) s :=
    Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hs y)
  rw [ENNReal.ofReal_pow hn]

private theorem scale_power {x : ℝ} (hx : 0 < x) (n m : ℕ) (hm : 12 ≤ m) {U : ℝ} (hU : 0 ≤ U) :
    U*x^m / ((2:ℝ)^n)^(m-6) ≤ U * (x / (2:ℝ)^(n/2))^m := by
  have ht : n/2*m ≤ n*(m-6) := by
    have hn := Nat.div_mul_le_self n 2
    have hd : m ≤ 2*(m-6) := by omega
    exact (Nat.mul_le_mul_left (n/2) hd).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hn)
  rw [div_pow,← mul_div_assoc,← pow_mul,← pow_mul]
  exact div_le_div_of_nonneg_left (mul_nonneg hU (pow_nonneg (by positivity) _))
    (by positivity) (pow_le_pow_right₀ one_le_two ht)

theorem moments (h : Bounds) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ N : ℕ, 2^v ≤ N → ∀ o : Site, block o v ⊆ box N →
        Delay.whole τ v N (fun s => (ENNReal.ofReal (Marked.stay
          (observedSites (box N) (block o v)) s))^p) ≤
            ENNReal.ofReal (C * clock (XY.freeState τ) v ^ p) := by
  let m := 2*(p+6)+1
  have ho : Odd m := ⟨p+6,rfl⟩
  obtain ⟨V,hV,hc⟩ := block_power h (by unfold m; omega) ho
  refine ⟨cost h + V,add_pos (cost_pos h) hV,fun τ v hv N hN o hb => ?_⟩
  refine Mixed.single h hv hN (show p ≤ m by unfold m; omega)
    (Clock.clock_pos τ v) ?_ hV.le (hc τ v hv N hN o hb)
  unfold Marked.stay
  fun_prop

theorem mixed (h : Bounds) (p : ℕ) :
    ∃ C > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ N : ℕ, 2^v ≤ N → ∀ i n : ℕ, i+n = v → ∀ o : Site, block o v ⊆ box N →
        Delay.whole τ v N (fun s => cellMax o i n s *
          (ENNReal.ofReal (Marked.stay (observedSites (box N) (block o v)) s))^p) ≤
          ENNReal.ofReal (C * clock (XY.freeState τ) v ^ (p+1) / (2:ℝ)^(n/2)) := by
  let m := 2*(p+6)+1
  have ho : Odd m := ⟨p+6,rfl⟩
  have hm : 7 ≤ m := by unfold m; omega
  obtain ⟨V,hV,hc⟩ := block_power h hm ho
  obtain ⟨U,hU,hd⟩ := menu h hm ho
  refine ⟨cost h + (U+V),add_pos (cost_pos h) (add_pos hU hV),
    fun τ v hv N hN i n he o hb => ?_⟩
  have hx := (hd τ v hv N hN i n he o hb).trans (ENNReal.ofReal_le_ofReal
    (scale_power (Clock.clock_pos τ v) n _ (by unfold m; omega) hU.le))
  have hg := Clock.clock_pos τ v
  rw [pow_succ',mul_div_assoc,← div_mul_eq_mul_div]
  refine Mixed.pair h hv hN (show p+1 ≤ m by unfold m; omega) (by positivity) hg
    (measurable_cellMax o i n) ?_ hU.le hV.le hx (hc τ v hv N hN o hb)
  unfold Marked.stay
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
