module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Response

/-! The price of the positive comparison can be made small before
passing to the two eigenvectors. First choose the outer cutoff, then
the price parameter. The inner cutoff is chosen only after the
transfer time and the remote distance have both been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Collision.Probe (resolve read tail_at)
open Cloud (Stage)
open Collision.Evolution (Budget)
open Collision.Ring (factor)
open Collision.Projection (Proper Reading lead main base)

variable {ν : State} {z : UnitFn} {Δ ε : ℝ} {Q : Budget ν z Δ}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s : ℝ}
    {W : Peak.Windows}

theorem response_at {Γ : Ring.Gauge} {Q : Evolution.BudgetAt ν z Γ}
    (h : SelectedAt ν X₀ z μ Γ q) (hb : Ring.BoxBound ν z Γ) (hQ : Flow.Ready q Q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hc : Γ.rate W.r ≤ Q.C) (hq : 1 ≤ Q.T) (hε : 0 < ε) {H : ℝ} (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R t : ℝ}, 10 ≤ R → Probe.Ratio Γ k H R → Q.M*|t| ≤ 1/16 →
      ∀ u : ℝ, 0 < u → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ a in (stage q.main : Filter Stage),
      ∃ F : Reading, 0 ≤ F [] [] ∧ |read W a.2 F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε ∧
        let H := Projection.mainAt ν z Γ (base W t) k R (lead s) (Projection.tail s) a
        |F [] [] - H [] []| ≤ ξ ∧ |read W a.2 F - read W a.2 H| ≤ ξ := by
  obtain ⟨M,hM,hready⟩ := hs.ready
  obtain ⟨C,hC,hsharp⟩ := main_control_at q.main (Q := Q) h.along W k hc hq hM hH
  obtain ⟨η,hη,hprice⟩ := tail_at h.control hb W hC hε
  obtain ⟨L,hL,hctl⟩ := hsharp η hη
  obtain ⟨K,hK,hcut⟩ := hprice L hL
  refine ⟨K,hK,?_⟩
  intro R t hr hR ht u hu' ξ hξ
  have h₀ := Projection.base_fits_at (Q := Q) W.pos hr hc hq ht
  have hx : 0 < ξ/4 := by positivity
  obtain ⟨T,hT,hv,hp,hv',hw'⟩ := ((Signed.late_at q.main h.along h₀ hr hs hx).and
    (tendsto_natCast_atTop_atTop.eventually hready)).exists
  obtain ⟨Q',hc',hm',hT'⟩ := Projection.large_budget_at h.control Q.capacity Q.large T
  have h₁ : 1 ≤ Q'.T := by
    rw [hT']
    have hm := mul_nonneg Q.capacity.1.le (abs_nonneg (T:ℝ))
    linarith only [hm]
  have h₂ : Q'.M * |(T:ℝ)| + Q'.M * |(T:ℝ)| + (base W t).total Q'.M ≤ Q'.T := by
    rw [Projection.base_total,hm',hT']
    linarith only [ht]
  obtain ⟨A,hA,hbound⟩ := actual_bound_at q.main Q' h.along W k hr hs T
  obtain ⟨δ,ζ,hδ,_,hζ,hcost⟩ := hcut A hA
  have hf := Projection.base_fits_at (Q := Q') hδ hr (hc.trans_eq hc'.symm)
    h₁ (by rw [hm'];exact ht)
  have hQ' : Flow.Ready q Q' := by
    unfold Flow.Ready
    rw [hc']
    exact hQ
  obtain ⟨D,hD,hfit,hclose⟩ := Signed.pass_at h hQ' hd hs hr hv hδ hf h₂ (lt_min hx hζ)
  have hcontrol := hctl hr hR ht _ _ hp hv' hw'.1 (hw'.2 true)
  have hpay := combined_paid_at q.main h.along hD hfit W k R η hK hu'
  have hscale := div_pos (hs.scale_pos T) (Projection.unit_pos_at Γ
    (by linarith only [hr] : 0 < R) k)
  filter_upwards [hpay,hcontrol,hbound hδ hD hfit,hclose true,hclose false,hT,
    h.stage.eventually hcost]
    with a h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [show Coupled.useStack true (base W t) = base W |t| from Projection.absolute_base W t] at h₆
  have hten := h₉ h₅ h₄ (fun P N hP hn => (h₆ P N hP hn).trans (min_le_right ..))
  exact ⟨_,resolve (h₃.scale hscale.le) hu' hten hξ
    (fun P N hP hn => (h₇ P N hP hn).trans (min_le_left ..)) h₈⟩

theorem response (h : Selected ν X₀ z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hc : factor Δ W.r ≤ Q.C) (hq : 1 ≤ Q.T) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M*|t| ≤ 1/16 →
      ∀ u : ℝ, 0 < u → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ a in (stage q.main : Filter Stage),
      ∃ F : Reading, 0 ≤ F [] [] ∧ |read W a.2 F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε ∧
        let H := main ν z Δ (base W t) k R (lead s) (Projection.tail s) a
        |F [] [] - H [] []| ≤ ξ ∧ |read W a.2 F - read W a.2 H| ≤ ξ := by
  obtain ⟨K,hK,hp⟩ := response_at (W := W) h.general (Ring.box_bound h.toRegular)
    (Flow.ready_power q Q) hd hs hc hq hε zero_lt_one
  refine ⟨K,hK,?_⟩
  intro R t hr ht u hu ξ hξ
  simpa only [Projection.main_power] using hp hr (Probe.ratio_power Δ k R) ht u hu ξ hξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
