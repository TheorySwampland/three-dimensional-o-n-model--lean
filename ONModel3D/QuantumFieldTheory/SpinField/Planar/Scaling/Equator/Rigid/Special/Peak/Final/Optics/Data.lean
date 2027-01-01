module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Assemble the normalized data for the physical field.
All increments use the common exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

theorem budget_bounds (hb : 1 ≤ B) (he : 1 ≤ E) (h : budget B E ≤ R) :
    variation B E ≤ R ∧ slopeCost B E * charge ≤ R ∧ payment B E * charge ≤ R ∧
    2*E*(5*E) ≤ R := by
  have h₁ := (price_pos hb he).le
  have h₂ := (mul_nonneg (zero_le_one.trans hb) h₁).trans (slope_ge hb he)
  have h₃ := (mul_nonneg two_pos.le h₁).trans (payment_ge hb he)
  have hc := zero_le_one.trans charge_one
  have hp := zero_le_one.trans he
  have h₄ : 0 ≤ 2*E*(5*E) := by positivity
  unfold budget at h
  constructor
  · linarith only [h,h₄,mul_nonneg h₂ hc,mul_nonneg h₃ hc]
  constructor
  · linarith only [h,h₁,h₄,mul_nonneg h₃ hc]
  exact ⟨by linarith only [h,h₁,h₄,mul_nonneg h₂ hc],
    by linarith only [h,h₁,mul_nonneg h₂ hc,mul_nonneg h₃ hc]⟩

theorem At.data (h : At (exp m) s t c) (hb : Constants F.ν B) (hw : 1 ≤ w.f)
    (hr : budget B (exp m) ≤ R) {L : ℝ} (hl : 2+3*m ≤ L) (d : Point 2) :
    Single.LocalSourceD F w t s c d (B^2) L R := by
  obtain ⟨hv,hs,_⟩ := budget_bounds hb.price.1 h.one hr
  refine ⟨h.positive hb (zero_lt_one.trans_le hw) d,?_,h.center_price.trans hl,?_⟩
  · intro y hy
    rw [← sqrt_eq_rpow]
    have hh := h.spatial hb hw d y 0
    rw [sub_zero] at hh
    exact hh.trans (mul_le_mul hv (root_gain hy) (norm_nonneg _)
      ((price_pos hb.price.1 h.one).le.trans hv))
  intro J hj g hg
  exact (h.slope hb hw d hj hg).split
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hs (zero_le_one.trans hj))

theorem data (hs : s ∈ Icc (exp (-m)) (exp m)) (hm : 0 ≤ m)
    (hb : Constants F.ν B) (hw : 1 ≤ w.f)
    (hr : budget B (exp m) ≤ R) {L : ℝ} (hl : 2+3*m ≤ L) :
    Single.Data F w s (1+3*m) (exp m) (B^2) L R ∧
    ∀ t ∈ Icc (0:ℝ) (1+3*m), ∀ c, ‖c‖ ≤ exp m → ∀ d : Point 2, ‖d‖ ≤ exp m →
      Single.LocalSourceD F w t s c d (B^2) L R := by
  have h₀ : Range (exp m) s := by
    have hp := (exp_pos _).trans_le hs.1
    refine ⟨one_le_exp hm,hp,hs.2,?_⟩
    rw [inv_le_comm₀ hp (exp_pos _),← exp_neg]
    exact hs.1
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1+3*m)) (c : Point 2) (hc : ‖c‖ ≤ exp m) :
      At (exp m) s t c := by
    refine ⟨h₀,ht.1,(exp_le_exp.mpr ht.2).trans_eq ?_,hc⟩
    rw [exp_add,show exp (3*m) = exp m ^ 3 by rw [mul_comm,exp_mul]; norm_cast]
  refine ⟨?_,fun t ht c hc d _ => (ha t ht c hc).data hb hw hr hl d⟩
  refine ⟨fun t ht c hc => (ha t ht c hc).data hb hw hr hl c,?_⟩
  intro t ht c hc t' ht' d hd
  have h := ha t ht c hc
  have k := ha t' ht' d hd
  obtain ⟨hv,_,hp,he⟩ := budget_bounds hb.price.1 h.one hr
  have hR := (price_pos hb.price.1 h.one).le.trans hv
  let D := delta t t' c d
  have hs' := sqrt_nonneg D
  dsimp only
  rw [← sqrt_eq_rpow]
  constructor
  · obtain ⟨u,v,hu,hv',he'⟩ := (h.difference k hb hw).split
      (R := R*√D) (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hp hs')
    refine ⟨_,⟨mul_nonneg hR hs',le_rfl⟩,v,u,hv',hu,?_⟩
    rw [smul_sub] at he'
    exact (sub_eq_sub_iff_add_eq_add.mp he').trans (add_comm ..)
  exact (h.length_change t' d 0).trans
    ((mul_le_mul_of_nonneg_left (delta_factor h k) (by positivity : 0 ≤ 2 * exp m)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hs'))

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
