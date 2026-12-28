module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Shell

/-! At a simultaneous inner record one may fix any remote sink
before selecting the window. The ordinary exponent can be any
positive number. A singleton covers every bounded inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit

open Filter NonGaussian Qualification
open StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

variable {α B p ρ C : ℝ}

theorem selected_of_history (hp : 0 < p) (hC : 1 ≤ C) (hρ : 3/2 < ρ) (hr : ρ < 3) :
    ∃ δ > (0:ℝ), ∀ (β : Band) (i : ℕ),
      Charge.Regular (X β) p C (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^i) →
      ∀ x : Site, Selected (XY.freeState β) x (2^i) 9 δ := by
  obtain ⟨c,hc,hh⟩ := Harmonic.shell hp hC hρ hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  obtain ⟨δ,hδ,h⟩ := selected_of_shell 9 hc hC (by linarith only [hρ] : 0 ≤ ρ) hr
  obtain ⟨ε,hε,he⟩ := selected_small (2^N) (by positivity)
  refine ⟨min δ ε,lt_min hδ hε,fun β i hx hb x => ?_⟩
  rcases le_total N i with hi|hi
  · obtain ⟨W,hw,hw',ht⟩ := hN i hi β hx hb
    exact (h β i hb ⟨W,⟨hw,hw'⟩,ht⟩ x).mono (Active.band β) (min_le_left ..)
  have hs := he β _ (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hi) x
  exact (hs.enlarge (by decide : 1 ≤ 9)).mono (Active.band β) (min_le_right ..)

/-- The shell comparison for arbitrary charge slope, assuming a
positive ordinary history exponent at the inner radius as well. -/
theorem comparison_of_history (hα : 0 < α) (hB : 0 < B)
    (hp : 0 < p) (hC : 1 ≤ C) (hρ : 3/2 < ρ) (hr : ρ < 3) :
    ∃ K > (0:ℝ), ∃ M : ℕ, ∀ (β : Band) (i j : ℕ), i+M ≤ j →
      Charge.Regular (X β) (1+α) B (2^j) →
      Charge.Regular (X β) p C (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^i) →
      ((2:ℝ)^i / 2^j) * A (XY.freeState β) (2^j) * amplitude (XY.freeState β) (2^i) ≤
        K * A (XY.freeState β) (2^i) * NearLeg.width (XY.freeState β) ρ j := by
  obtain ⟨δ,hd,hs⟩ := selected_of_history hp hC hρ hr
  obtain ⟨K,hK,M,hm⟩ := compare 9 1 hd hα hB (by linarith only [hρ] : 0 ≤ ρ) hr
  refine ⟨K,hK,M,fun β i j hij hJ hI hb => hm β i j hij hJ _ (sink_mem _) ?_
    (sink_nonpos _) (hs β i hI hb _)⟩
  rw [norm_sink,Nat.cast_pow,Nat.cast_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Visit
