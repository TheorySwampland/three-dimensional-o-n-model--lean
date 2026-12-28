module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

/-! Apply the two-end transfer at the budget and cutoffs chosen by the
price estimate. Both dose signs use the same finite ensemble. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (Cycle stage unitReading)
open Collision.Probe (read)
open Cloud (Stage)
open Collision.Projection (Proper Reading lead base)

variable {ν : Path} {z : UnitFn} {ε : ℝ}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s : ℝ}
    {W : Peak.Windows}

theorem response_at {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (h : SelectedAt ν X₀ z μ Γ q) (hb : Return.BoxBound ν z Γ) (hQ : Flow.Ready q Q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    {γ β : ℝ} (hx : Flow.RatesAt q ν z Γ (unitReading μ) false 0 (2*s^2) γ)
    (hy : Flow.RatesAt q ν z Γ (unitReading μ) true k (2*s^2) β)
    (hc : Γ.rate W.r ≤ Q.C) (hq : 1 ≤ Q.T) (hε : 0 < ε) {H : ℝ} (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R t : ℝ}, 10 ≤ R → Probe.Ratio Γ k H R → Q.M*|t| ≤ 1/16 →
      ∀ u : ℝ, 0 < u → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ a in (stage q.main : Filter Stage),
      ∃ F : Reading, 0 ≤ F [] [] ∧ |read W a.2 F| ≤ (K+(4*u)⁻¹)*F [] [] + u*ε ∧
        let H := Projection.mainAt (ν a.2) z Γ (base W t) k R (lead s) (Projection.tail s) a
        |F [] [] - H [] []| ≤ ξ ∧ |read W a.2 F - read W a.2 H| ≤ ξ := by
  obtain ⟨K, hK, he⟩ := prepare_at h hb hQ hs hc hq hε hH
  refine ⟨K, hK, ?_⟩
  intro R t hr hR ht u hu ξ hξ
  obtain ⟨T,Q',δ,ζ,hδ,hT,hQ',hf,hbound,hζ,hfinal⟩ := he hr hR ht u hu ξ hξ
  obtain ⟨D,hD,hfit,hclose⟩ := Signed.pass_at h hQ' hd hs hx hy hr hT hδ hf hbound hζ
  exact hfinal D hD hfit hclose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
