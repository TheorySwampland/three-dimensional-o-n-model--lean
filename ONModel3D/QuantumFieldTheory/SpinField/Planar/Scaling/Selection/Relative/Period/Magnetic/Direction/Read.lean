module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Field

/-! Directional words evaluated at the reference state. One step of
restriction can be moved through an entire word without charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Filter
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable (d : Direction ι X) {n : ℕ} {f g : X → Y}

def read (n : ℕ) (f : X → Y) : List ι → Y
  | [] => f (d.point n)
  | i :: w => read (n+1) (d.step n i f) w

theorem read_congr (hf : f =ᶠ[𝓝 (d.point n)] g) (w : List ι) :
    d.read n f w = d.read n g w := by
  induction w generalizing n f g with
  | nil => exact hf.eq_of_nhds
  | cons i w ih => rw [read,read]; exact ih (d.step_congr hf i)

theorem read_zero (n : ℕ) (w : List ι) : d.read n (fun _ => (0 : Y)) w = 0 := by
  induction w generalizing n with
  | nil => rfl
  | cons i w ih => rw [read,d.step_const,ih]

theorem read_const (n : ℕ) (y : Y) (i : ι) (w : List ι) :
    d.read n (fun _ => y) (i :: w) = 0 := by
  rw [read,d.step_const,d.read_zero]

theorem read_id (n : ℕ) (i : ι) (w : List ι) :
    d.read n id (i :: w) = d.read (n+1) (d.column n i) w := by
  rw [read,d.step_id]

variable [CompleteSpace Y]

theorem read_pull (hf : AnalyticAt ℝ f (d.point n)) (w : List ι) :
    d.read (n+1) (f ∘ d.relax n) w = d.read n f w := by
  induction w generalizing n f with
  | nil => rw [read,read,Function.comp_apply,d.base]
  | cons i w ih =>
    rw [read,read,d.read_congr (d.step_pull hf i)]
    exact ih (d.step_analytic hf i)

theorem read_add (hf : AnalyticAt ℝ f (d.point n)) (hg : AnalyticAt ℝ g (d.point n))
    (w : List ι) : d.read n (fun x => f x + g x) w = d.read n f w + d.read n g w := by
  induction w generalizing n f g with
  | nil => rfl
  | cons i w ih =>
    rw [read,read,read,d.read_congr (d.step_add hf hg i)]
    exact ih (d.step_analytic hf i) (d.step_analytic hg i)

theorem read_linear (hf : AnalyticAt ℝ f (d.point n)) (L : Y →L[ℝ] Z) (w : List ι) :
    d.read n (L ∘ f) w = L (d.read n f w) := by
  induction w generalizing n f with
  | nil => rfl
  | cons i w ih =>
    rw [read,read,d.read_congr (d.step_linear hf i L)]
    exact ih (d.step_analytic hf i)

omit [CompleteSpace Y] in
theorem read_eval [CompleteSpace Z] {u : X → Y →L[ℝ] Z}
    (hu : AnalyticAt ℝ u (d.point n)) (y : Y) (w : List ι) :
    d.read n (fun x => u x y) w = d.read n u w y :=
  d.read_linear hu (ContinuousLinearMap.apply ℝ Z y) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
