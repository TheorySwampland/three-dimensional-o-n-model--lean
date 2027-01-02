module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Composition

/-! Relate the formal substitution of any actual graded reading to finite samples on the same detector curve. -/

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

omit [FiniteDimensional ℝ E] in
theorem read_ray (P : FormalMultilinearSeries ℝ E ℝ) (x : E) :
    Coordinate.read (origin P) (ContinuousLinearMap.id ℝ ℝ) P x = Word.Profile.ray P x := by
  ext i
  rw [Word.Profile.ray,coeff_mk]
  cases i with
  | zero =>
    rw [Coordinate.read_zero]
    exact congrArg (P 0) (Subsingleton.elim _ _)
  | succ i => rw [Coordinate.read_succ]; rfl

theorem substituted (h : Arm.Graded u) (T : FormalMultilinearSeries ℝ E E) (x : E) (n : ℕ) :
    linked n (replace T u x,fun t => u (Coordinate.curve n T x t)) := by
  have he := Coordinate.comp (Arm.represent u) T (ContinuousLinearMap.id ℝ ℝ)
    (origin (Arm.represent u)) x n
  have hr (y : E) : Word.Profile.ray (Arm.represent u) y = u y := by
    ext i
    rw [Word.Profile.ray,coeff_mk,h.diagonal]
  have hh : Coordinate.read (origin (Arm.represent u)) (ContinuousLinearMap.id ℝ ℝ)
      ((Arm.represent u).comp T) x = replace T u x := by
    rw [← origin_comp T (Arm.represent u),read_ray]
    rfl
  simpa only [hh,read_ray,hr] using he

def Models (k m : ℕ) (T : FormalMultilinearSeries ℝ E E) (x : E)
    (u : E → Direction) (f : ℝ → ℝ) : Prop :=
  Arm.Graded u ∧ Fits k m (replace T u x) f

theorem Models.read (hk : k ≤ m) (hm : m ≤ n) (h : Arm.Graded u)
    (T : FormalMultilinearSeries ℝ E E) (x : E) :
    Models k (n^2) T x u (fun t => whole m (u (Coordinate.curve n T x t))) :=
  ⟨h,of_linked hk hm (substituted h T x n)⟩

theorem Models.congr (h : Models k m T x u f) (hu : ∀ y, u y = v y)
    (hf : ∀ t, f t = g t) : Models k m T x v g := by
  rwa [← funext hu,← funext hf]

theorem Models.mul (h : Models k m T x u f) (h' : Models k n T x v g) (hT : T 0 = 0) :
    Models k (m+n) T x (fun z => u z*v z) (fun t => f t*g t) := by
  refine ⟨h.1.mul h'.1,?_⟩
  rw [Lag.replace_mul hT h.1 h'.1]
  exact h.2.mul h'.2

theorem Models.sub (h : Models k m T x u f) (h' : Models k m T x v g) (hT : T 0 = 0) :
    Models k m T x (fun z => u z-v z) (fun t => f t-g t) := by
  refine ⟨h.1.sub h'.1,?_⟩
  have he := Lag.replace_add hT (h.1.sub h'.1) h'.1 x
  simp only [sub_add_cancel] at he
  rw [eq_sub_of_add_eq he.symm]
  exact h.2.sub h'.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
