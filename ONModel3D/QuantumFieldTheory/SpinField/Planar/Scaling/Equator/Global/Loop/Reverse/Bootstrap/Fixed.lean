module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed slit widths suffice for the eight-radius arm

The two covered ends and the interior of the unmeasured diameter cost
a scale-independent constant. Only the endpoint prices multiply the
variable budget. Those coefficients are chosen arbitrarily small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse Arm.Slot Arm.Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C D K d : ℝ} {v : ℝ → ℝ}

theorem Small.tips (hj : Small S C D v) (h : Tube.Box S Λ R)
    (ht : TranslationInvariant S) (hc : 0 < C) (hd : 0 < D)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) :
    ∀ η > (0:ℝ), ∃ l ∈ Ioc (0:ℝ) (1/2),
      ∀ᶠ r in atTop, west S r l + east S r l ≤ η*(1+v r) := by
  intro η hη
  have hb := h.positive {0}
  have hk : 0 < cost C (S {0}) D := by unfold cost; positivity
  obtain ⟨l,hl,hu,hp⟩ := width hk hη (by norm_num : (0:ℝ)<1/90000)
  refine ⟨l,⟨hl,hu.trans (by norm_num)⟩,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hv' := hv r hr
  have h₁ := tip (hj r hr) h.submod h.exterior (h.site ht) (by positivity)
    hd hr hl hu (by linarith only [mul_le_mul_of_nonneg_right hu hr.le,hr])
  exact h₁.trans ((price hb hv' l C D).trans (mul_le_mul_of_nonneg_right hp (by positivity)))

theorem Small.fixed (hj : Small S C D v) (h : Tube.Box S Λ R)
    (ht : TranslationInvariant S) (hc : 0 < C) (hd : 0 < D)
    (hK : 0 ≤ K) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω K d)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) :
    ∀ l ∈ Ioc (0:ℝ) (1/2), ∀ η > (0:ℝ), ∃ e ∈ Ioc (0:ℝ) l, ∃ B : ℝ,
      ∀ᶠ r in atTop, middle S r l e ≤ B + η*(1+v r) := by
  intro l hl η hη
  have hb := h.positive {0}
  have hk : 0 < cost C (S {0}) D := by unfold cost; positivity
  have hl' := hl.1
  obtain ⟨s,hs,hu,hp⟩ := width hk hη (by positivity : (0:ℝ)<min (1/16000000) (l/7))
  obtain ⟨hu',hu''⟩ := le_min_iff.mp hu
  have h₀ : 7*s ≤ l := by linarith only [hu'']
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hu']
  have hy : s^2/4 ≤ l := by nlinarith only [hs,hu',h₀]
  let e := s^2/4/8
  have he : 0 < e := by unfold e; positivity
  let P := 2*Column.amount K e
  refine ⟨e,⟨he,(div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans hy⟩,P+P,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop D,
    (tendsto_id.const_mul_atTop he).eventually_ge_atTop d] with r hr h₁ h₂
  have hv' := hv r hr
  have hg : Column.Layout r (s^2/4) l e := ⟨hr,he,by unfold e; ring,hx,hy⟩
  have hb' := prior_cost hr hs hu' h₀ (by positivity : 0 < C*(1+v r)) hd h₁
    (hj r hr) (h.entropy ht) h.exterior e
  have hy' := hb'.trans ((price hb hv' s C D).trans
    (mul_le_mul_of_nonneg_right hp (by positivity)))
  exact (hg.middle h hK hw h₂).trans ((add_le_add hy' le_rfl).trans_eq (add_comm ..))

theorem Small.absorbed (hj : Small S C D v) (h : Tube.Box S Λ R)
    (ht : TranslationInvariant S) (hc : 0 < C) (hd : 0 < D)
    (hK : 0 ≤ K) (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω K d)
    (hv : ∀ r > (0:ℝ), 0 ≤ v r) : Absorbed S v := by
  intro δ hδ
  obtain ⟨l,hl,hh⟩ := hj.tips h ht hc hd hv (δ/2) (half_pos hδ)
  obtain ⟨e,he,B,hm⟩ := hj.fixed h ht hc hd hK hw hv l hl (δ/2) (half_pos hδ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hh.and hm).and
    ((tendsto_id.const_mul_atTop he.1).eventually_ge_atTop d))
  have hs := h.entropy ht
  have hb := h.positive {0}
  refine ⟨max (16*S {0}*T^2) (K*(14+4+2*4/e)+B+δ),le_max_of_le_left (by positivity),?_⟩
  intro r hr
  rcases le_total r T with hr' | hr'
  · exact (Arm.Envelope.initial hs T r ⟨hr,hr'⟩).trans
      ((le_max_left ..).trans (le_add_of_nonneg_right (mul_nonneg hδ.le (hv r hr))))
  obtain ⟨⟨h₁,h₂⟩,hd'⟩ := hT r hr'
  exact (arm h ht hK hw hl.1 hl.2 he.1 he.2 hr hd').trans
    (le_trans (by linarith only [h₁,h₂] : _ ≤ K*(14+4+2*4/e)+B+δ + δ*v r)
      (add_le_add (le_max_right ..) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
