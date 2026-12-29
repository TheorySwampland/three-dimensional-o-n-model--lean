module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Rate
public import UniqueCFT.Entropy.Loop.Fillet.Slide
import Mathlib.Tactic.Linarith

/-! # Choose a common rectangle by a horizontal telescope -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

theorem level_sum (hm : SiteBound S M) (hd : d ≤ e) {v : ℝ} (hv : 0 ≤ v) (hl : T ≤ l) :
    (∫ x in Ioc (-l) (-T), level S k (l-v) (q+v) H d e (x+v)) -
      (∫ x in Ioc (-l) (-T), level S k l q H d e x) =
      (∫ x in Ioc (-(l-v)) (-T+v), level S k (l-v) (q+v) H d e x) -
        (∫ x in Ioc (-l) (-T+v), level S k l q H d e x) +
        (∫ x in Ioc (-T) (-T+v), level S k l q H d e x) := by
  have hx := neg_le_neg hl
  have hu : -T ≤ -T+v := le_add_of_nonneg_right hv
  have hi (a c : ℝ) := level_integrable hm hd k l q H a c 0
  simp only [add_zero] at hi
  rw [show -(l-v) = -l+v by ring,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le (add_le_add_left hx v),
    ← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le (hx.trans hu),
    ← intervalIntegral.integral_of_le hu,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hi _ _))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr (hi _ _))]
  ring

theorem pick (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    {K ε : ℝ} (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hR : 0 < R)
    (h₀ : 0 ≤ d) (hd : d ≤ e) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ N : ℝ, ∃ l q H : ℝ, max N T < l ∧ max N T < q ∧ max N T < H ∧ e < H ∧
      (∫ x in Ioc (-l) (-T), level S k (l-2*R) (q+2*R) H d e (x+2*R)) -
      (∫ x in Ioc (-l) (-T), level S k l q H d e x) ≤ ε := by
  have hΔ := sub_nonneg.mpr hd
  let δ := ε/(4*R*(e-d+1))
  have hp : 0 < δ := by unfold δ; positivity
  have hu : δ*(e-d)*(2*R) < ε/2 := by
    have heq : δ*(4*R*(e-d+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [heq,mul_pos hp hR]
  obtain ⟨b,hb,hb'⟩ := small_half hK hh hp
  filter_upwards [eventually_ge_atTop (b+2*R)] with T hT N
  let H := max N T + b + e + 1
  have h₁ : max N T < H := by unfold H; linarith only [hb,hd,h₀]
  have h₂ : T+b ≤ H := by unfold H; linarith only [le_max_right N T,hd,h₀]
  have h₃ : e+b ≤ H := by unfold H; linarith only [le_max_right N T,hT,hR,hb]
  have h₄ : 0 < H := by linarith only [h₃,hb,hd,h₀]
  let L := fun l q => ∫ x in Ioc (-l) (-T+2*R), level S k l q H d e x
  have hL (l q : ℝ) (hl : H ≤ l) (hq : H ≤ q) :
      |L l q| ≤ M*(e-d)*b + δ*(e-d)*l := by
    have h₅ : -l+b ≤ -T+2*R := by linarith only [h₂,hl,hR]
    have h₆ : IntegrableOn (level S k l q H d e) (Ioc (-l) (-T+2*R)) := by
      simpa using level_integrable hm hd k l q H (-l) (-T+2*R) 0
    have hbnd (u v c : ℝ) (huv : u ≤ v)
        (hc : ∀ x ∈ Ioc u v, |level S k l q H d e x| ≤ c) :
        |∫ x in Ioc u v, level S k l q H d e x| ≤ c*(v-u) := by
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := c) measure_Ioc_lt_top
        (fun _ hx => (Real.norm_eq_abs _).trans_le (hc _ hx))).trans_eq ?_
      rw [Real.volume_real_Ioc_of_le huv]
    have htip := hbnd _ _ _ (show -l ≤ -l+b by linarith) (fun _ _ =>
      level_bound hd (fun _ _ => cutPressure_bound hm _ _ _))
    have hi := hbnd _ _ _ h₅ (fun _ hx => level_bound hd (fun _ hy =>
      (interior hs hm he hx.1.le (by linarith only [hT,hx.2])
        (h₄.le.trans hq) (h₀.trans hy.1.le) (by linarith only [h₃,hy.2])).trans hb'))
    have h₇ : -l ≤ -l+b := le_add_of_nonneg_right hb.le
    have hj : Disjoint (Ioc (-l) (-l+b)) (Ioc (-l+b) (-T+2*R)) :=
      Set.disjoint_left.mpr fun _ hp' hq' => hq'.1.not_ge hp'.2
    unfold L
    rw [← Ioc_union_Ioc_eq_Ioc h₇ h₅,setIntegral_union hj measurableSet_Ioc
      (h₆.mono_set (Ioc_subset_Ioc_right h₅)) (h₆.mono_set (Ioc_subset_Ioc_left h₇))]
    rw [add_sub_cancel_left] at htip
    exact (abs_add_le ..).trans (add_le_add htip (hi.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hT,hb]) (mul_nonneg hp.le hΔ))))
  obtain ⟨l,q,hl,hq,hfee⟩ := slide (show 0 < 2*R by positivity)
    (mul_nonneg hp.le hΔ) hu L hL
  refine ⟨l,q,H,h₁.trans_le hl,h₁.trans_le hq,h₁,by linarith only [h₃,hb],?_⟩
  rw [level_sum hm hd (by positivity) (by linarith only [h₂,hl,hb])]
  have hw : |∫ x in Ioc (-T) (-T+2*R), level S k l q H d e x| ≤ δ*(e-d)*(2*R) := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := δ*(e-d)) measure_Ioc_lt_top
      (fun x hx => (Real.norm_eq_abs _).trans_le (level_bound hd fun y hy =>
        (interior hs hm he (by linarith only [h₂,hl,hx.1]) (by linarith only [hT,hx.2])
          (h₄.le.trans hq) (h₀.trans hy.1.le) (by linarith only [h₃,hy.2])).trans hb'))).trans_eq ?_
    rw [Real.volume_real_Ioc_of_le (by linarith only [hR]),add_sub_cancel_left]
  exact (add_le_add hfee (le_abs_self _ |>.trans hw)).trans (by linarith only [hε,hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
