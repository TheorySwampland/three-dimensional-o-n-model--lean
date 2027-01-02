module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Guide
import Mathlib.Tactic.Positivity

/-! Give the central analytic guide using the measured quotient while leaving the finite-volume identification to fixed orders and one real price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Normalize (total total_regular)

open Translation.Packet (scaled)
variable {T : ℕ → Tilt A} {x : MarkedTable A}
    {D : ℕ → ℂ → Finset Site → ℂ} {i K N' : ℕ} {γ E : ℝ}

set_option maxHeartbeats 2800000 in
theorem Funded.guide (h : Funded m H x T D s) (geo : Geometry m H r u δ)
    (hA : Aligned m x) (hs : 0 < s) (hx : Scales x) :
    Translation.Interior.Guide (reading T D x) (s/2) := by
  have h₀ := half_pos hs
  refine ⟨h₀,?_,?_,h.close geo hA hs hx⟩
  · intro V f hf
    obtain ⟨B,c,hB,hc,hc',he⟩ := h V.card
    obtain ⟨b,hb⟩ := (window_contains V).exists
    refine ⟨B*exp (B*(s/2)) * exp (B*(s/2/2)*(b+2:ℝ)),fun z => ?_⟩
    obtain ⟨n,hn⟩ := (window_contains (StatisticalMechanics.move z V)).exists
    have hv : (StatisticalMechanics.move z V).card ≤ V.card := by
      simp [StatisticalMechanics.move]
    have hmove : ∃ a, StatisticalMechanics.move z V ⊆
        StatisticalMechanics.move a (Translation.window b) := ⟨z,map_subset_map.mpr hb⟩
    filter_upwards [he,eventually_ge_atTop (8*n)] with i hi hni
    have hr := hi.regular hni hn hv hmove (hf.shift z) geo hs hc hx
    refine ⟨hr.mono (ball_subset_ball (half_le_self hs.le)),?_⟩
    intro t ht
    have hu : ‖t‖ = s/2/2 := by simpa [Metric.mem_sphere] using ht
    simpa only [hu] using hi.bound hni hn hv hmove (hf.shift z) geo hs hB hc hc' hx
      (sphere_subset_ball (half_lt_self h₀) ht)
  intro p
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  have hb := zero_lt_one.trans_le hB
  refine ⟨B*exp (B*(s/2)),B,by positivity,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 3] with i hi hni n hn V hV hp f hf
  have hm := Translation.centered n hV
  have hr := hi.regular hn hV hp hm hf geo hs hc hx
  refine ⟨hr.mono (ball_subset_ball (half_le_self hs.le)),?_⟩
  intro t ht
  refine (hi.bound hn hV hp hm hf geo hs hB hc hc' hx ht).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show n+2 ≤ i by omega)) (by positivity))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
