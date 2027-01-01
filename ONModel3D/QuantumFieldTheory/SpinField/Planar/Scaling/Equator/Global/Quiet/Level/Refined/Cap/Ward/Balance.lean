module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Place
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Balance of the two measured chart radii on every compact spherical
source. These radii are reciprocal in the great circle about the
given center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical Real Set
open Loop (patch)
open Ward.Sphere (count)

variable {Q : FieldLaw 2} {Δ c t R ρ : ℝ} {w : ℂ} {p : ℝ × ℝ}

theorem Component.balanced (T : Component Q Δ) (d : Scalar.Law Q c Δ) (hT : 1 ≤ t)
    (hp : p ∈ patch) (hρ : ρ ∈ Icc (2/5:ℝ) (11/5)) (h : Polar.Placed p w R ρ)
    (n : ℕ) :
    balance ρ (T.diagonal (Level.orbit p • w) (Level.orbit p*R) (Trial.cut d hT n))
      (T.diagonal (Level.orbit p • w)
        (Reciprocal.radius (Level.orbit p • w) (Level.orbit p*R)) (Trial.cut d hT n)) = 0 := by
  have hρ' : ρ ∈ Ioo (0:ℝ) π :=
    ⟨by linarith only [hρ.1],by linarith only [hρ.2,pi_gt_three]⟩
  have hr : 0 < Level.orbit p*R := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rw [Polar.size,mul_div_cancel₀ _ (orbit_pos hp).ne']
      exact Corner.Shape.radius_pos hρ'
    exact mul_pos (orbit_pos hp) (Physical.gap_one (ratio_mem hp)).pos
  let a := Trial.cut d hT n
  let C := π * T.density c (pair a.f) (pair_compact a.support) 0 / ‖a.wave‖^2
  let z := Level.orbit p • w
  let b := Level.orbit p * R
  rw [T.cut_value d hT _ hr n,T.cut_value d hT _ (Reciprocal.pos _ hr) n]
  change balance ρ (C * count z b) (C * count z (Reciprocal.radius z b)) = 0
  have he : balance ρ (count z b) (count z (Reciprocal.radius z b)) = 0 :=
    Sphere.placed hp hρ' h
  rw [← mul_zero C,← he]
  unfold balance
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
