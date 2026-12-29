module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Uniform

/-! # Uniform control of the true short arms and their discarded angles

The first-angle diagonal bound initializes the disk estimate. The
sampled slope and the two polygon prices then control every translated
time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M z B E : ℝ} {V W : ℕ → ℝ → ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {U : ℕ → ℝ → ℝ}

theorem start (hs : StripEntropy S M) (hl : Potential.Power.Linear V)
    (hd : ∀ t, diskLog S t ≤ V 0 t t)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) (k : ℕ) :
    ∃ H, Initial S k H := by
  obtain ⟨K,hK,hK'⟩ := strip_bound hs hx
  obtain ⟨D,_,hD⟩ := hl
  have hu (t : ℝ) : diskLog S t ≤ D := by
    have hh := (abs_le.mp (hD 0 t)).2
    rw [Nat.cast_zero,zero_add,mul_one] at hh
    exact (hd t).trans hh
  exact initial (show LogEstimate S M K D from ⟨hs,hK,hK',hu⟩) k

theorem Sample.arms (h : Sample S (Potential.opening z)) (hs : StripEntropy S M)
    (hf : FlipInvariant S) (hl : Potential.Power.Linear V) (hd : ∀ t, diskLog S t ≤ V 0 t t)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) (he : Transfer S) (hc : SeamBudget S)
    (k : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, ∀ u ∈ Ioc (0:ℝ) 1,
      (∫ s in Potential.band k, arm S u (t+s)) ≤ A * u ^ (-1/4:ℝ) := by
  obtain ⟨H,hH⟩ := start hs hl hd hx k
  obtain ⟨A,hA,hA'⟩ := (gain hs hf he hc z k).control hs h hH
  refine ⟨A,hA,fun t u hu => ?_⟩
  simpa only [zero_mul,add_zero] using hA' t u hu

theorem Sample.leakage (h : Sample S (Potential.opening z)) (hs : StripEntropy S M)
    (hf : FlipInvariant S) (hl : Potential.Power.Linear V) (hd : ∀ t, diskLog S t ≤ V 0 t t)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) (he : Transfer S) (hc : SeamBudget S) :
    Straight.Leakage S (Potential.opening z) := by
  intro k
  obtain ⟨H,hH⟩ := start hs hl hd hx k
  exact (gain hs hf he hc z k).loss_bound hs h hH

theorem bound (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hb : Potential.Aperture (Potential.opening z) B)
    (hu : Shoulder S g (Potential.opening z) U)
    (hl : Potential.Power.Linear V) (hv : Potential.Variation V (g ∘ Potential.opening z) W)
    (hw : ∀ j x y, 0 ≤ W j x y) (hd : ∀ t, diskLog S t ≤ V 0 t t)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ E) (he : Transfer S) (hc : SeamBudget S) :
    Straight.Leakage S (Potential.opening z) :=
  (sample hs hb hu hv hw hl hx).leakage hs hf hl hd hx he hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
