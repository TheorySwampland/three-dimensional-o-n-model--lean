module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Aim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rigid move records both its plane map and its action on unit
normals. Large tilts are broken into small moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path

open Metric Set Real
open Refined.Latitude (belt widths)
open scoped ComplexConjugate

def turn (u : Circle) (z : ℂ) : ℂ := (u : ℂ) * z

def tip (α : ℝ) (z : ℂ) : ℂ :=
  (z + 2 * (tan (α/2) : ℂ)) / (1 - (tan (α/2) : ℂ) * z / 2)

def spin (u : Circle) (p : Aim) : Aim where
  v := p.v
  w := (u : ℂ) * p.w
  unit := by simpa [norm_mul] using p.unit

def tilt (α : ℝ) (p : Aim) : Aim where
  v := cos α * p.v - sin α * p.w.re
  w := ⟨sin α * p.v + cos α * p.w.re, p.w.im⟩
  unit := by
    have h := p.unit
    rw [Complex.sq_norm,Complex.normSq_apply] at h ⊢
    dsimp only
    linarith only [h,congrArg (fun t => t * (p.v^2+p.w.re^2)) (sin_sq_add_cos_sq α)]

inductive Step : (ℂ → ℂ) → (Aim → Aim) → Prop where
  | turn (u : Circle) : Step (Path.turn u) (spin u)
  | tip {α : ℝ} (ha : |α| ≤ 1/100000) : Step (Path.tip α) (tilt α)

inductive Chain : Aim → Aim → Aim → Aim → Prop where
  | refl (p q : Aim) : Chain p q p q
  | move {φ f} (s : Step φ f) {p q : Aim}
      (hp : p.Safe) (hq : q.Safe) (hp' : (f p).Safe) (hq' : (f q).Safe) :
      Chain p q (f p) (f q)
  | symm {p q p' q' : Aim} : Chain p q p' q' → Chain p' q' p q
  | trans {p q p' q' p'' q'' : Aim} : Chain p q p' q' → Chain p' q' p'' q'' → Chain p q p'' q''

theorem half_cos {α : ℝ} (ha : |α| ≤ 1/100000) : 1/2 < cos (α/2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  linarith only [one_sub_sq_div_two_le_cos (x := α/2),h]

theorem tan_bound {α : ℝ} (ha : |α| ≤ 1/100000) : |tan (α/2)| ≤ 1/10000 := by
  have hc := half_cos ha
  rw [tan_eq_sin_div_cos,abs_div,abs_of_pos (by linarith : 0 < cos (α/2)),
    div_le_iff₀ (by linarith)]
  apply (abs_sin_le_abs (x := α/2)).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path
end
