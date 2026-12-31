module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The chosen observer satisfies the hypotheses of the complete
meridian sweep. In particular the same two polar neighborhoods
remain excluded after reflection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T C l s : ℝ}

local notation "𝓜" => planeNet G.net

theorem Scale.window (p : Scale l s) (m : Seamless 𝓜) :
    Sweep.Window G (fan (left l)) (𝓜 (observer (left l) (chip l) (gap s))) (gap s/4) := by
  have hh := (left_mem p.length.1).1
  have hp := gap_pos s
  have h₁ : gap s ≤ chip l := by linarith only [p.gap_small,hp]
  have h₂ : gap s/4 ≤ left l := by
    have he := p.fits
    unfold left
    unfold radius at he
    linarith only [h₁,he,p.length.1]
  refine ⟨⟨by positivity,by linarith only [p.gap_small,p.chip_small]⟩,
    fan_open _,fan_rim m hh,fan_inv _,fun _ ht _ hz => fan_right hh (positive_re ht.1 hz),
    (ball_subset_ball h₂).trans (fan_contains hh),?_,
    fun _ ht => m.planar.locality (observer_frame hh ht.1),
    m.planar.locality (observer_tip hh hp h₁ h₂),?_⟩
  · rw [inter_comm]
    exact m.planar.locality Pivot.reserve_apart
  intro u hu
  rw [hu _ (observer_open _ _ _) (observer_zero hh),observer,reserve_fixed (fan_inv _)]

theorem ring_cost (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hg : Disk.Great G ξ)
    (v : Vacuum (ξ T)) (hc : 0 < C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (p : Scale l s) : RingCost (ξ T) 𝓜 l s C :=
  Sweep.bound m hr hg v (p.window m) hu hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
