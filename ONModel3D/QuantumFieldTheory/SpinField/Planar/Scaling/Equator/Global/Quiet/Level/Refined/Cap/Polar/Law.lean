module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Projection
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polar disks in the auxiliary angular comparison are measured
at a signed offset fixed after choosing the latitude. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Set Metric Filter MeasureTheory Real
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Latitude (height belt angle_range cos_angle)
open Refined.Dyadic (region)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Sweep (magnify)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {z : ℝ × ℝ} {ρ : ℝ}

def Law (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Select.Selected G (ξ T) t → ∀ θ ∈ belt, ∀ d ∈ Icc (-(1:ℝ)/100) (1/100),
    ∀ᵐ r : ℝ, (θ,r) ∈ patch →
      Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.polar (θ,r) (r+d)) →
      region G (ξ T) t (θ,r) (Bow.polar (θ,r) (r+d)) = capEnergy F Δ T (r+d)

theorem height_zero (x : ℂ) : Latitude.height 0 0 x = cos (Corner.Shape.angle x) := by
  simp [Latitude.height,cos_angle]

theorem eq (hz : z ∈ patch) (hr : ρ ∈ Ioo 0 π) :
    Bow.polar z ρ = ball 0 (Corner.Shape.radius ρ / Level.orbit z) := by
  ext y
  have he := angle_range (Level.orbit z • y)
  change cos ρ < Latitude.height 0 0 (Level.orbit z • y) ↔ _
  rw [height_zero,strictAntiOn_cos.lt_iff_gt ⟨hr.1.le,hr.2.le⟩ ⟨he.1,he.2.le⟩,
    Corner.Shape.angle_lt_iff hr,mem_ball_zero_iff,lt_div_iff₀' (orbit_pos hz),norm_smul,
    Real.norm_of_nonneg (orbit_pos hz).le]

theorem mapped (hz : z ∈ patch) (hr : ρ ∈ Ioo 0 π) :
    magnify (Level.orbit z) (Bow.polar z ρ) = ball 0 (Corner.Shape.radius ρ) := by
  rw [eq hz hr]
  change Level.orbit z • (ball (0:ℂ) (Corner.Shape.radius ρ / Level.orbit z)) = _
  rw [smul_ball (orbit_pos hz).ne',smul_zero,
    Real.norm_of_nonneg (orbit_pos hz).le,mul_div_cancel₀ _ (orbit_pos hz).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
