module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Base
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Response

/-! The price of the positive comparison can be made small before
passing to the two eigenvectors. Use the same free law for the two
signs at each mesh. First choose the outer cutoff, then the price
parameter. The inner cutoff is chosen only after the
transfer time and the remote distance have both been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (Cycle stage)
open Collision.Probe (resolve read)
open Cloud (Stage)
open Collision.Projection (Proper Reading lead base)

variable {ν : Path} {z : UnitFn} {ε : ℝ}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s : ℝ}
    {W : Peak.Windows}

theorem prepare_at {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (h : SelectedAt ν X₀ z μ Γ q) (hb : Return.BoxBound ν z Γ) (hQ : Flow.Ready q Q)
    (hs : Proper k s)
    (hc : Γ.rate W.r ≤ Q.C) (hq : 1 ≤ Q.T) (hε : 0 < ε) {H : ℝ} (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R t : ℝ}, 10 ≤ R → Probe.Ratio Γ k H R → Q.M*|t| ≤ 1/16 →
      ∀ u : ℝ, 0 < u → ∀ ξ : ℝ, 0 < ξ →
      ∃ (T : ℝ) (Q' : BudgetAt ν z Γ) (δ ζ : ℝ) (hδ : 0 < δ),
        0 ≤ T ∧ Flow.Ready q Q' ∧ FitsAt Q' (Projection.band W R hδ) (base W t) ∧
        Q'.M * |T| + Q'.M * |T| + (base W t).total Q'.M ≤ Q'.T ∧ 0 < ζ ∧
        ∀ D : Evolution.Ensemble, Evolution.Average D →
          (∀ S ∈ D.support, FitsAt Q' (Projection.band W R hδ) S) →
          (∀ p, ∀ᶠ a in (stage q.main : Filter Stage),
            Projection.Close W a.2 δ ζ (Projection.actualAt p D (ν a.2) z Γ k R s T a)
              (Projection.mainAt (ν a.2) z Γ (Coupled.useStack p (base W t)) k R
                (Projection.X s T) (Projection.Y s T p) a)) →
      ∀ᶠ a in (stage q.main : Filter Stage),
      ∃ F : Reading, 0 ≤ F [] [] ∧ |read W a.2 F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε ∧
        let H := Projection.mainAt (ν a.2) z Γ (base W t) k R (lead s) (Projection.tail s) a
        |F [] [] - H [] []| ≤ ξ ∧ |read W a.2 F - read W a.2 H| ≤ ξ := by
  obtain ⟨M,hM,hready⟩ := hs.ready
  obtain ⟨C,hC,hsharp⟩ := main_control_at q.main (Q := Q) h.along W k hc hq hM hH
  obtain ⟨η,hη,hprice⟩ := tail_at h.control hb W hC hε
  obtain ⟨L,hL,hctl⟩ := hsharp η hη
  obtain ⟨K,hK,hcut⟩ := hprice L hL
  refine ⟨K,hK,?_⟩
  intro R t hr hR ht u hu' ξ hξ
  have h₀ := base_fits_at (Q := Q) W.pos hr hc hq ht
  have hx : 0 < ξ/4 := by positivity
  obtain ⟨T,hT,hv,hp,hv',hw'⟩ := ((Signed.late_at q.main h.along h₀ hr hs hx).and
    (tendsto_natCast_atTop_atTop.eventually hready)).exists
  obtain ⟨Q',hc',hm',hT'⟩ := large_budget_at h.control Q.capacity Q.large T
  have h₁ : 1 ≤ Q'.T := by
    rw [hT']
    have hm := mul_nonneg Q.capacity.1.le (abs_nonneg (T:ℝ))
    linarith only [hm]
  have h₂ : Q'.M * |(T:ℝ)| + Q'.M * |(T:ℝ)| + (base W t).total Q'.M ≤ Q'.T := by
    rw [Projection.base_total,hm',hT']
    linarith only [ht]
  obtain ⟨A,hA,hbound⟩ := actual_bound_at q.main Q' h.along W k hr hs T
  obtain ⟨δ,ζ,hδ,_,hζ,hcost⟩ := hcut A hA
  have hf := base_fits_at (Q := Q') hδ hr (hc.trans_eq hc'.symm)
    h₁ (by rw [hm'];exact ht)
  have hQ' : Flow.Ready q Q' := by
    unfold Flow.Ready
    rw [hc']
    exact hQ
  refine ⟨T, Q', δ, min (ξ/4) ζ, hδ, hv, hQ', hf, h₂, lt_min hx hζ, ?_⟩
  intro D hD hfit hclose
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
