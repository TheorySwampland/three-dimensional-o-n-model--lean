module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Outcome

/-! Choose one polynomial cutoff for all lower orders, including the last few live scales below the ordinary window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Filter Finset Network Critical
open Fold.Lag.Band
open TreeJet (late late_high)
open Real (exp)
open scoped Classical Topology

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] {F : Flow.Frame κ}
    {l : Filter ℕ} {T : ℕ → ℕ} {Y : ℕ → X → X → Lag.Band.Field κ}
    {K d j k n i : ℕ} {ε : ℝ}

/-- Uniformly over all the levels of a second, possibly shorter relay. -/
theorem all_rungs (h : Secured l T Y F k)
    (h₀ : ∀ K ≥ 1, Started l T Y F K k) (hε : 0 < ε) :
    ∃ K ≥ 1, ∀ᶠ z in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      ∀ d ≥ K, ∀ i n, Cut F d z.2 i n → ∀ q : Fin (n+1), ∀ c o, o ≤ k →
      |Y z.1 x y z.2 (rung F i n q) c o| ≤ exp (ε*z.2) := by
  obtain ⟨ρ,γ,σ,_,_,_,_,hv⟩ := h
  obtain ⟨a,ha,he⟩ := Lag.Band.choose k hε
  obtain ⟨K,hK,hv⟩ := hv a ε ha hε
  obtain ⟨C,hC,hp⟩ := hv.holding (h₀ K hK) ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hp,late_high.eventually (enlarge he C),late_high.eventually
    (eventually_ge_atTop 1)] with z hu ht hj x hx y hy d hd i n hc q c o ho
  have hr := hc.active q
  have hs : Lag.Band.Live F K z.2 (rung F i n q) :=
    ⟨hr.1,(pow_le_pow_right₀ (Nat.one_le_cast.mpr hj) hd).trans hr.2⟩
  exact (peak_bound (Y z.1 x y) hs c ho a).trans ((mul_le_mul (hu x hx y hy)
    (Lag.Band.level_order ha.le ho z.2) (Lag.Band.level_pos ..).le (zero_le_one.trans hC)).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
