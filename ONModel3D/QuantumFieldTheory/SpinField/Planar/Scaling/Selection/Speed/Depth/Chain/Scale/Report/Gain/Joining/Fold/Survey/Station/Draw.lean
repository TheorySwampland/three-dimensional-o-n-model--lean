module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction

/-! Read one more coordinate after any previous draws. The error on a bounded test is controlled by the actual conditional variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Trace
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω X Y Z W : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

def branch (K : Kernel (W × X) Y) (f : X → Y → Z) (w : W) : Kernel X Z where
  mass x := (push K (f x)).mass (w,x)
  nonneg _ _ := (push K _).nonneg ..
  one _ := (push K _).one ..

def extend (R : Kernel W X) (K : Kernel (W × X) Y) (f : X → Y → Z) : Kernel W Z where
  mass w := (bind R (branch K f w)).mass w
  nonneg _ _ := (bind R (branch K f _)).nonneg ..
  one _ := (bind R (branch K f _)).one ..

theorem apply_extend (R : Kernel W X) (K : Kernel (W × X) Y) (f : X → Y → Z)
    (w : W) (g : Z → ℝ) :
    apply (extend R K f) w g = apply R w (fun x => apply K (w,x) (fun y => g (f x y))) := by
  change apply (bind R (branch K f w)) w g = _
  rw [apply_bind]
  exact congrArg (apply R w) (funext fun x => apply_push K (w,x) (f x) g)

omit [Fintype Y] [Fintype Z] in
theorem redraw (p : Law Ω) (f : Ω → Y) (a : Ω → X) (g : Y → Z)
    (G : Y → X → ℝ) (hb : ∀ y x, |G y x| ≤ 1) :
    |p.mean (fun x => G (f x) (a x)) -
      p.mean (fun x => ∑ b, conditional univ p.mass (g ∘ f) a (g (f x)) b * G (f x) b)| ≤
      Trace.cost univ p.mass f a g := by
  have he : p.mean (fun x => ∑ b, conditional univ p.mass f a (f x) b * G (f x) b) =
      p.mean (fun x => G (f x) (a x)) :=
    condition_mean (fun x _ => p.positive x) f a (fun v => G v.1 v.2)
  rw [← he,Law.mean,Law.mean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (p.positive _),← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    (p.positive _).le
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
