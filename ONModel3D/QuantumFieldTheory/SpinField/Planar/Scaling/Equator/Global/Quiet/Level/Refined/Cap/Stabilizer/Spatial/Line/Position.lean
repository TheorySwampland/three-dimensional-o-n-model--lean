module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Pole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three physical point maps compose to the Euclidean reflection fixing the given disk center and the time axis through it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line

open Set Metric Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (factor)
open Stress (reflection)
open Stress.Geometry (interaction_radius radius_sq reflection_apply reflection_symm reflection_orthogonal)
open scoped Matrix

variable {w p q n : ℂ} {r t b a : ℝ} {x : Point 2}

def mirror (w n : ℂ) (x : Point 2) := (matrix n)ᵀ *ᵥ (x-planeLift w) + planeLift w

theorem time (hn : ‖n‖ = 1) (w : ℂ) (x : Point 2) :
    mirror w n x 0 = x 0 := by
  rw [mirror,reflected hn]
  simp [planeLift]
  rfl

theorem zero (n : ℂ) (x : Point 2) : mirror 0 n x = (matrix n)ᵀ *ᵥ x := by
  have he : planeLift 0 = 0 := by
    ext j
    fin_cases j <;> simp [planeLift]
  rw [mirror,he,sub_zero,add_zero]

theorem inside (hn : ‖n‖ = 1) (hb : 0 < b) (hk : minor b ^ 2*a = major b ^ 2 -
    2*((x-planeLift (first w n b)) ⬝ᵥ (planeLift (second w n b)-planeLift (first w n b)))) :
    x + a • (planeLift (second w n b)-planeLift (first w n b)) = mirror w n x := by
  rw [difference,first,lift,← sub_sub,dotProduct_smul,sub_dotProduct,smul_dotProduct,
    dot hn,smul_eq_mul,smul_eq_mul] at hk
  have h₁ : a*minor b = 2*((x-planeLift w) ⬝ᵥ planeLift n) := by
    apply mul_right_cancel₀ (right hb).ne'
    unfold minor major at hk
    unfold minor
    linarith only [hk]
  rw [difference,smul_smul,mul_neg,h₁,neg_smul,mirror,reflected hn]
  abel

theorem action (hn : ‖n‖ = 1) (hb : 0 < b) (w : ℂ) (hx : x ∈ future) :
    let p := first w n b
    let q := second w n b
    let y := Disk.turn p (major b) x
    let z := Disk.turn q (minor b) y
    factor p (major b) z * factor q (minor b) y * factor p (major b) x = 1 ∧
      Disk.turn p (major b) z = mirror w n x := by
  obtain ⟨h₁,h₂,h₃⟩ := through (left hb) (right hb) hx (cross hn w b)
  exact ⟨h₁,h₃.trans (inside hn hb h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line
end
