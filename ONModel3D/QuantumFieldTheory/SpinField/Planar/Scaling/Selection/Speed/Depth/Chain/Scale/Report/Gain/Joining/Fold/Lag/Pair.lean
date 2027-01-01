module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Shadow

/-! Use the signed joint experiment for the numerator, keeping the subtraction
of the vacuum term at every degree. Its constant term is a covariance on the
very same finite set of letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Reference Finset PowerSeries WordJet
open Meet.Mixing (mean)
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (w : List Signal.Mark) {S : Finset Site}

def read (x : X) (g : (↥S → A) → Direction) : Direction :=
  ∑ a, Profile.ray (U (-(j:ℤ)) S a s) x * g a

theorem read_graded {g : X → (↥S → A) → Direction}
    (h : ∀ a, Arm.Graded fun x => g x a) :
    Arm.Graded fun x => read U s j x (g x) :=
  Arm.Graded.sum fun a _ => (Profile.ray_graded _).mul (h a)

def insertMarked (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) : Direction :=
  pair (read U s j x) (product j w m) (V x y ∘ core j w) * normalize m U s j w x

theorem inserted_graded {V : X → X → (↥(box (j^2)) → A) → Direction} (y : X)
    (h : ∀ a, Arm.Graded fun x => V x y a) :
    Arm.Graded fun x => insertMarked m U s j w V x y := by
  unfold insertMarked pair
  refine Arm.Graded.mul (Arm.Graded.sub (Arm.Graded.mul ?_ ?_) (Arm.Graded.mul ?_ ?_))
    (normalize_graded m U s j w)
  · exact read_graded U s j fun a => (h (core j w a)).mul (Arm.Graded.constant _)
  · exact read_graded U s j fun _ => Arm.Graded.one
  · exact read_graded U s j fun a => h (core j w a)
  · exact read_graded U s j fun _ => Arm.Graded.constant _

variable [MeasurableSpace A] {q : Letters A}

theorem read_zero (he : ∀ S a, Selection.Path.origin (U (-(j:ℤ)) S a s) = entries q S a)
    (x : X) (g : (↥S → A) → Direction) :
    constantCoeff (read U s j x g) = mean q S (fun a => constantCoeff (g a)) := by
  rw [read,map_sum,mean]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul,← coeff_zero_eq_constantCoeff_apply,Profile.ray,coeff_mk,← he]
  exact congrArg (· * _) (congrArg (U _ S a s 0) (Subsingleton.elim _ _))

def covariance (q : Letters A) (V : (↥(box (j^2)) → A) → ℝ) : ℝ :=
  mean q (sites j w) (fun a => V (core j w a) * product j w m a) -
    mean q (sites j w) (V ∘ core j w) * mean q (sites j w) (product j w m)

theorem insertMarked_zero [MeasurableSingletonClass A]
    (he : ∀ S a, Selection.Path.origin (U (-(j:ℤ)) S a s) = entries q S a)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) :
    constantCoeff (insertMarked m U s j w V x y) =
      covariance m j w q (fun a => constantCoeff (V x y a)) * units m w q := by
  have hm (S : Finset Site) :
      Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := S) = mean q S := by
    funext f
    rw [Function.comp_apply,Profile.base,Profile.test_zero,mean]
    exact sum_congr rfl fun a _ => by rw [he,mul_comm]
  have ho : mean q (sites j w) (fun _ => 1) = 1 := by
    simp only [mean,mul_one,Meet.Reading.total]
  rw [insertMarked,map_mul,normalize_zero _ _ _ _ _ hm]
  simp only [pair,map_sub,map_mul,read_zero U s j he,Function.comp_apply,
    constantCoeff_C,map_one,ho,mul_one,covariance,Function.comp_def]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
