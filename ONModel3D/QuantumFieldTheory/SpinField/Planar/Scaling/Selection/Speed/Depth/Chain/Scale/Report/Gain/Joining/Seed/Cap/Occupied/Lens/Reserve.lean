module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the chart loss before the magnetic width, the
occurrence price and the pressure scale. No bound on the product
of magnetic width and logarithmic scale is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open Network.Volume (unitVolume unitVolume_pos)
open Spherical.Mixed.Terminal (inflation)
open Spherical.Mixed.Pocket (surface)
open Real (exp)

variable {κ : Type} {F : Frame κ} {K ε ζ : ℝ} {η : Wide}

def distortion (K : ℝ) := (32:ℝ)^3 * (16*K)^3

def drag (F : Frame κ) (K : ℝ) :=
  gapRate F.ratio.val * distortion K * (4^3*3*unitVolume)

def ticket (F : Frame κ) (K ε : ℝ) :=
  exp (ε * (1+gapRate F.ratio.val * distortion K * Folded.supplement (192*K*F.period)))

structure Reserve (F : Frame κ) (K ε ζ : ℝ) (η : Wide) : Prop where
  positive : 0 < ε
  terminal : η.val * surface K ≤ ε
  marks : 2*ε ≤ ζ
  gap : η.val*inflation (16*K)+ε*distortion K*8^3 ≤ ζ
  tail : 2*ε*drag F K ≤ ζ

theorem reserve (F : Frame κ) (hK : 0 < K) (hζ : 0 < ζ) :
    ∃ ε > (0:ℝ), ∃ e > (0:ℝ), ∀ η : Wide, η.val ≤ e → Reserve F K ε ζ η := by
  have hd : 0 < distortion K := by unfold distortion; positivity
  have ht : 0 < drag F K := by
    have hp := unitVolume_pos
    have hq := gapRate_pos F.ratio.val
    unfold drag
    positivity
  have hs : 0 < surface K := by unfold surface inflation; positivity
  let d := 3 + distortion K*8^3 + 2*drag F K
  let ε := ζ/d
  have h : 0 < d := by unfold d; positivity
  have hε : 0 < ε := div_pos hζ h
  have he : ε*d = ζ := div_mul_cancel₀ _ h.ne'
  refine ⟨ε,hε,ε/surface K,div_pos hε hs,?_⟩
  intro η hη
  have h₁ := (le_div_iff₀ hs).mp hη
  have h₂ : η.val * inflation (16*K) ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity : 0 ≤ 2048*(16*K)^3)) η.nonneg).trans h₁
  unfold d at he
  exact ⟨hε,h₁,
    by linarith only [he,hε,mul_pos hε hd,mul_pos hε ht],
    by linarith only [he,hε,h₂,mul_pos hε ht],
    by linarith only [he,hε,mul_pos hε hd]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
