module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Response

/-! The price of the positive comparison can be made small before
passing to the two eigenvectors. First choose the outer cutoff, then
the price parameter. The inner cutoff is chosen only after the
transfer time and the remote distance have both been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test

open Collision Filter
open Collision.Probe (resolve read tail)
open Cloud (Stage mesh_limit)
open Collision.Evolution (Budget)
open Collision.Ring (factor)
open Collision.Projection (Proper Reading lead main base)

variable {ν : State} {z : UnitFn} {Δ ε : ℝ} {Q : Budget ν z Δ}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s : ℝ}
    {W : Peak.Windows}

theorem response (h : Selected ν X₀ z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hc : factor Δ W.r ≤ Q.C) (hq : 1 ≤ Q.T) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R t : ℝ}, 10 ≤ R → Q.M*|t| ≤ 1/16 →
      ∀ u : ℝ, 0 < u → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ a in (stage q.main : Filter Stage),
      ∃ F : Reading, 0 ≤ F [] [] ∧ |read W a.2 F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε ∧
        let H := main ν z Δ (base W t) k R (lead s) (Projection.tail s) a
        |F [] [] - H [] []| ≤ ξ ∧ |read W a.2 F - read W a.2 H| ≤ ξ := by
  obtain ⟨M,hM,hready⟩ := hs.ready
  obtain ⟨C,hC,hsharp⟩ := main_control q.main (Q := Q) W k hc hq hM
  obtain ⟨η,hη,hprice⟩ := tail h.toRegular Q.grid W hC hε
  obtain ⟨L,hL,hctl⟩ := hsharp η hη
  obtain ⟨K,hK,hcut⟩ := hprice L hL
  refine ⟨K,hK,?_⟩
  intro R t hr ht u hu' ξ hξ
  have h₀ := Projection.base_fits (Q := Q) W.pos hr hc hq ht
  have hx : 0 < ξ/4 := by positivity
  obtain ⟨T,hT,hv,hp,hv',hw'⟩ := ((Signed.late q.main h₀ hr hs hx).and
    (tendsto_natCast_atTop_atTop.eventually hready)).exists
  obtain ⟨Q',hc',hm',hT'⟩ := Projection.large_budget h.toRegular Q.grid Q.capacity Q.large T
  have h₁ : 1 ≤ Q'.T := by
    rw [hT']
    have hm := mul_nonneg Q.capacity.1.le (abs_nonneg (T:ℝ))
    linarith only [hm]
  have h₂ : Q'.M * |(T:ℝ)| + Q'.M * |(T:ℝ)| + (base W t).total Q'.M ≤ Q'.T := by
    rw [Projection.base_total,hm',hT']
    linarith only [ht]
  obtain ⟨A,hA,hbound⟩ := actual_bound q.main Q' W k hr hs T
  obtain ⟨δ,ζ,hδ,_,hζ,hcost⟩ := hcut A hA
  have hf := Projection.base_fits (Q := Q') hδ hr (hc.trans_eq hc'.symm)
    h₁ (by rw [hm'];exact ht)
  obtain ⟨D,hD,hfit,hclose⟩ := Signed.pass h hd hs hr hv hδ hf h₂ (lt_min hx hζ)
  have hcontrol := hctl hr ht _ _ hp hv' hw'.1 (hw'.2 true)
  have hpay := combined_paid q.main hD hfit W k R η hK hu'
  have hscale := div_pos (hs.scale_pos T) (Projection.unit_pos Δ
    (by linarith only [hr] : 0 < R) k)
  filter_upwards [hpay,hcontrol,hbound hδ hD hfit,hclose true,hclose false,hT,
    (mesh_limit.mono_left (cluster_le q.main)).eventually hcost]
    with a h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [show Coupled.useStack true (base W t) = base W |t| from Projection.absolute_base W t] at h₆
  have hten := h₉ h₅ h₄ (fun P N hP hn => (h₆ P N hP hn).trans (min_le_right ..))
  exact ⟨_,resolve (h₃.scale hscale.le) hu' hten hξ
    (fun P N hP hn => (h₇ P N hP hn).trans (min_le_left ..)) h₈⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Test
