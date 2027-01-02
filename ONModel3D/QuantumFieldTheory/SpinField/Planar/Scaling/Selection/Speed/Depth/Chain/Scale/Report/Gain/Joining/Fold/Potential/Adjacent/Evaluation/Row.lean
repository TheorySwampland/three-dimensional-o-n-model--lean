module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Linear

/-! Model a finite physical row with its actual zero degree law and all the retained positive orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

open Recovery.Letter (Word)
open Actual.Ancestor
open Actual.Reverse (Row Test lift)
open Posterior (crop)
variable {A : Type} [Fintype A] {s r : ℕ} {hn : r ≤ s}
    {R : Row A s} {P : E → ℕ → Row A s} {U : ℝ → Row A s}
    {G₀ : E → Word A r → Direction} {V : ℝ → Test A r}

open Actual.Jet (Graded)

def row (R : Row A s) (P : E → ℕ → Row A s) (n : ℕ) (w : E) :=
  R + ∑ i : Fin n, P w i.val

omit [Fintype A] in
theorem row_grade (R : Row A s) (P : E → ℕ → Row A s)
    (hP : ∀ i, Graded (i+1) (fun w => P w i)) (z : Word A s) :
    Arm.Graded (fun w => Advance.value R (P w) z) := by
  intro i
  cases i with
  | zero =>
    refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ _ (R (Pi.single z 1)),fun w => ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply,Advance.value_base]
    simp
  | succ i =>
    obtain ⟨L,hL⟩ := (hP i).law (Arm.sample E (i+1)) (Pi.single z 1)
    exact ⟨L,fun w => by rw [Advance.value_succ,hL]⟩

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype A] in
theorem row_sum (R : Row A s) (P : E → ℕ → Row A s) (n : ℕ) (w : E) (z : Word A s) :
    whole n (Advance.value R (P w) z) = row R P n w (Pi.single z 1) := by
  rw [whole,sum_range_succ',coeff_zero_eq_constantCoeff_apply,Advance.value_base,
    row,LinearMap.add_apply,LinearMap.sum_apply,add_comm,← Fin.sum_univ_eq_sum_range]
  exact congrArg (R (Pi.single z 1) + ·) (sum_congr rfl fun _ _ => Advance.value_succ ..)

omit [Fintype A] in
theorem row_model (R : Row A s) (P : E → ℕ → Row A s)
    (hP : ∀ i, Graded (i+1) (fun w => P w i)) (hk : k ≤ n)
    (T : FormalMultilinearSeries ℝ E E) (x : E) (z : Word A s) :
    Models k (n^2) T x (fun w => Advance.value R (P w) z)
      (fun t => row R P n (Coordinate.curve n T x t) (Pi.single z 1)) :=
  (Models.read hk le_rfl (row_grade R P hP z) T x).congr
    (fun _ => rfl) (fun _ => row_sum R P n _ z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
