module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Measurement

/-! Extend the estimates to price zero by continuity, without dividing a vanishing marked entry by a power of zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem at_origin {q : ℂ → ℝ} (hs : 0 < s) (hq : ContinuousAt q 0)
    (h : ∀ t ∈ ball (0:ℂ) s, t ≠ 0 → q t ≤ B * exp (B*‖t‖)) :
    q 0 ≤ B := by
  have hr : ContinuousAt (fun z : ℂ => B * exp (B*‖z‖)) 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id.norm : ContinuousAt (fun z : ℂ => B*‖z‖) 0))
  have hlim := le_of_tendsto_of_tendsto
    (hq.continuousWithinAt (s := {(0:ℂ)}ᶜ)) (hr.continuousWithinAt (s := {(0:ℂ)}ᶜ))
    (show ∀ᶠ z : ℂ in 𝓝[≠] 0, q z ≤ B*exp (B*‖z‖) from by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs)]
        with z hz ht
      exact h z ht hz)
  simpa using hlim

variable [MeasurableSingletonClass A]

theorem Measurement.continuous (h : Measurement m H U N Z M F L s B c)
    (hs : 0 < s) :
    ContinuousAt (Z.mean ∅ F) 0 := by
  obtain ⟨_,_,_,hd,_,hp,_⟩ := h.physical
  rw [show Z.mean ∅ F = fun z => Normalize.numerator Z F z / Z.partition z from
    funext fun z => Attach.observe_eq _ _ h.test]
  exact (hp.physical 0 (mem_ball_self hs)).continuousAt.div
    (hd.physical 0 (mem_ball_self hs)).continuousAt (Z.partition_zero.trans_ne one_ne_zero)

theorem Measurement.bound (h : Measurement m H U N Z M F L s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hc : 0 ≤ c) (hc' : c ≤ Real.log 2/4) (hb : 0 ≤ B)
    (ht : t ∈ ball (0:ℂ) s) :
    ‖Z.mean ∅ F t‖ ≤ B * exp (B*‖t‖) := by
  by_cases ht₀ : t = 0
  · subst t
    simpa using at_origin hs (h.continuous hs).norm
      (B := B) (fun _ hz => h.away geo hs hc hc' hb hz)
  exact h.away geo hs hc hc' hb ht ht₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
