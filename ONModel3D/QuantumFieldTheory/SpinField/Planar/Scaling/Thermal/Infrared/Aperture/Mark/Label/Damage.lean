module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Weaken
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Receive

/-! Exterior tests on a dependent finite state compare to the same
free row throughout the leg replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label

open NonGaussian Thermal.Length
open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial boxDensity betaChi_pos)
open NearLeg (width)
open Qualification (amplitude)
open Critical (slidingConstant)

variable (τ : Band) {Λ : Finset Site} {r : ↥Λ → ℝ}
  {X Y : List Site} {w t x y z : Site} {ρ : ℝ} {j : ℕ}

local notation "ν" => XY.freeState τ

theorem pair_far (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    (hx : x ∈ Λ) (hy : y ∈ Λ) {n : ℕ} (h : (n:ℝ) ≤ ‖x - y‖) :
    (Mark.state τ r h0).pair x y ≤ axial ν n :=
  (Mark.pair_full τ hr h0 hx hy).trans (Return.Label.magnetic (Return.Active.band τ) (by rw [Dipole.Label.Far,dist_eq_norm]; exact h))

theorem visit_far (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    {Z : ℝ} (hZ : NearLeg.Control ν ρ j Z) (hZ' : 0 ≤ Z)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ) (h₁ : (2:ℝ)^j ≤ ‖y - x‖) (h₂ : (2:ℝ)^j ≤ ‖z - x‖) :
    (Mark.state τ r h0).visit x y z ≤ Z * slidingConstant * boxDensity ν (2^j) * width ν ρ j := by
  have hν := Return.Active.band τ
  refine (Mark.visit_full τ hr h0 hx hy hz).trans ?_
  rw [Return.Label.center hν]
  refine (hZ _ _ h₁ h₂).trans ?_
  have hd : boxDensity ν (Charge.Tail.radius (z-x)) ≤ slidingConstant * boxDensity ν (2^j) := by
    refine density_far hν (by positivity) ?_
    have h₃ : ((2^j : ℕ) : ℝ) ≤ (Charge.Tail.radius (z-x) : ℝ) := by
      rw [Charge.Tail.radius_sub,dist_eq_norm]
      exact_mod_cast h₂
    exact_mod_cast h₃
  have hw := (Ratio.Window.width_pos hν ρ j).le
  calc Z * boxDensity ν (Charge.Tail.radius (z-x)) * width ν ρ j
      ≤ Z * (slidingConstant * boxDensity ν (2^j)) * width ν ρ j := by gcongr
    _ = _ := by ring

theorem spaced_mono {P : List Site} {d d' r : ℕ} (s : Spaced P t d r) (h : d' ≤ d) (hr : r ≤ d') :
    Spaced P t d' r :=
  ⟨s.pos,hr,s.spread.imp fun hf => hf.mono (by omega),s.last⟩

theorem norm_far {a b c : Site} {n : ℝ} (h : n + 2*(2:ℝ)^j ≤ dist a b)
    (hb : ‖c - b‖ ≤ (2:ℝ)^j) : n + (2:ℝ)^j ≤ ‖a - c‖ := by
  have h1 := norm_add_le (a - c) (c - b)
  rw [sub_add_sub_cancel,← dist_eq_norm] at h1
  have h2 : (0:ℝ) ≤ (2:ℝ)^j := by positivity
  linarith only [h,h1,hb,h2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Label
end
