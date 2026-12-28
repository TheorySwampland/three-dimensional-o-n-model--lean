module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Hessian

/-! # Uniform forward difference bounds carry over to centered derivatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

def increment (a : Spacing) (v : Site) (f : Site → ℝ) (y : Site) :=
  a.val⁻¹ * (f (y+v) - f y)

/-- The same bound for all differences of order at most n, each in
physical units and allowing any one-cell displacement. -/
def Regular (a : Spacing) (B : ℝ) : ℕ → (Site → ℝ) → Prop
  | 0, f => ∀ y, |f y| ≤ B
  | n+1, f => (∀ y, |f y| ≤ B) ∧ ∀ v ∈ box 1, Regular a B n (increment a v f)

theorem Regular.bound (hf : Regular a B n f) (y : Site) : |f y| ≤ B := by
  cases n
  · exact hf y
  exact hf.1 y

theorem Regular.nonneg (hf : Regular a B n f) : 0 ≤ B :=
  (abs_nonneg _).trans (hf.bound 0)

theorem Regular.move (hf : Regular a B (n+1) f) {v : Site} (hv : v ∈ box 1) :
    Regular a B n (increment a v f) :=
  hf.2 v hv

theorem Regular.mono (hf : Regular a B n f) (h : B ≤ C) : Regular a C n f := by
  induction n generalizing f with
  | zero => exact fun y => (hf.bound y).trans h
  | succ n ih => exact ⟨fun y => (hf.bound y).trans h,fun _ hv => ih (hf.move hv)⟩

theorem half_bound {f g : Site → ℝ} (hf : ∀ y, |f y| ≤ B) (hg : ∀ y, |g y| ≤ B)
    (y : Site) : |(f y-g y)/2| ≤ B := by
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),div_le_iff₀ two_pos,mul_two]
  exact (abs_sub _ _).trans (add_le_add (hf y) (hg y))

theorem Regular.half_sub (hf : Regular a B n f) (hg : Regular a B n g) :
    Regular a B n (fun y => (f y - g y)/2) := by
  induction n generalizing f g with
  | zero => exact half_bound hf.bound hg.bound
  | succ n ih =>
    refine ⟨half_bound hf.bound hg.bound,fun v hv => ?_⟩
    have he : increment a v (fun y => (f y-g y)/2) =
        fun y => (increment a v f y - increment a v g y)/2 := by
      funext y
      unfold increment
      ring
    rw [he]
    exact ih (hf.move hv) (hg.move hv)

theorem Regular.central (hf : Regular a B (n+1) f) (i : Fin 3) :
    Regular a B n (diff a i f) := by
  have he : diff a i f = fun y =>
      (increment a (axisStep i) f y - increment a (-axisStep i) f y)/2 := by
    funext y
    rw [diff,increment,increment,sub_eq_add_neg y]
    ring
  rw [he]
  exact (hf.move (step_mem i)).half_sub (hf.move (negative_mem i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
