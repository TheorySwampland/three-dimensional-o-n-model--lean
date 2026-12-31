module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Supports
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the retained spacing witness for the measured sequence and avoid it with the auxiliary sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge

open Set Metric Filter MeasureTheory
open Refined.Section (Allowed Support Bound)
open Refined.Cell (envelope)
open Refined.Dyadic (Original Spaced Small Supports cost step Decay)
open scoped ENNReal Topology Classical

variable {i j : ℂ × ℝ} {a b t s R κ u v C γ : ℝ}
    {K : Finset (ℂ × ℝ)} {n k : ℕ} {U A B E : Set ℂ}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Surface (State Sample)
open Refined.Reading (Ordinary)
open Refined.Boundary (multiplier)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {f g : ℕ → ℝ}
local notation "P" => placed (planeNet G.net) s

theorem comparable (hu : u ∈ Ioo (1:ℝ) 2) (hv : v ∈ Ioo (1:ℝ) 2) (n : ℕ) :
    step u n ≤ 2*step v n := by
  rw [step,step,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hu.2,hv.1]) (by positivity)

theorem tends_min (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun n => min (step u n) (step v n)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n =>
    lt_min (Dyadic.pos hu _) (Dyadic.pos hv _)⟩
  simpa only [min_self] using ((Dyadic.tends hu).mono_right nhdsWithin_le_nhds).min
    ((Dyadic.tends hv).mono_right nhdsWithin_le_nhds)

theorem grids (hv : v ∈ Ioo (1:ℝ) 2) (hK : ∀ i ∈ K, 0 < i.2)
    (he : ∀ᶠ n in atTop, Spaced K (step v (n+1))) :
    ∀ᵐ u : ℝ, u ∈ Ioo (1:ℝ) 2 → ∀ᶠ n in atTop, Grid K (step u n) (step v n) := by
  filter_upwards [safe hv,Dyadic.spaced hK] with u hu hu' ht
  have ht' := zero_lt_one.trans ht.1
  have hv' := zero_lt_one.trans hv.1
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [hu ht,hu' ht,eventually_ge_atTop (N+1),
    ((Dyadic.tends ht').mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one,
    ((Dyadic.tends hv').mono_right nhdsWithin_le_nhds).eventually_le_const zero_lt_one]
    with n hn hm hk hx hy
  refine ⟨Dyadic.pos ht' n,Dyadic.pos hv' n,hx,hy,hm,?_,hn⟩
  simpa only [show n-1+1=n by omega] using hN (n-1) (by omega)

theorem rate (h : Dyadic.Decay P x G.vacuum) (hk : κ ∈ Ioo (1:ℝ) 2)
    (ho : Original (envelope κ) E K) (hu : u ∈ Ioo (1:ℝ) 2) (hv : v ∈ Ioo (1:ℝ) 2)
    (he : ∀ᶠ n in atTop, Grid K (step u n) (step v n)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ n in atTop,
      Bound P x G.vacuum (envelope κ) E (step u n) (step v n)
        (Dyadic.cost C γ (min (step u n) (step v n))) := by
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded K
  obtain ⟨C,γ,hC,hγ,hy⟩ := h (K.card+36) R hR
  refine ⟨C,γ,hC,hγ,?_⟩
  have hm := tends_min (zero_lt_one.trans hu.1) (zero_lt_one.trans hv.1)
  filter_upwards [he,hm.eventually hy] with n hn ha U A B hd
  exact ha _ _ _ (small ho hk hn (comparable hu hv n) (comparable hv hu n) hR hr hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Bridge
end
