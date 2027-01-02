module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Row

/-! Model the signed insertion starting at degree zero, using the retained terms of its own finite field. -/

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
variable {H : Type} [AddCommGroup H] [Module ℝ H]

def marked (V : E → ℕ → H) (n : ℕ) (w : E) : H :=
  ∑ i : Fin n, V w i.val

def series (L : H →ₗ[ℝ] Test A r) (V : E → ℕ → H) (w : E) (z : Word A r) : Direction :=
  PowerSeries.mk fun d => L (V w d) z

omit [Fintype A] in
theorem field_grade (L : H →ₗ[ℝ] Test A r) (V : E → ℕ → H)
    (hV : ∀ i, Graded i (fun w => V w i)) (z : Word A r) :
    Arm.Graded (fun w => series L V w z) := by
  intro i
  obtain ⟨M,hM⟩ := ((hV i).map ((LinearMap.proj z).comp L)).scalar (Arm.sample E i)
  refine ⟨M,fun w => ?_⟩
  change M (fun _ => w) = coeff i (series L V w z)
  rw [series,coeff_mk]
  exact hM w

omit [Fintype A] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem field_sum (L : H →ₗ[ℝ] Test A r) (V : E → ℕ → H) (hn : 0 < n) (w : E)
    (z : Word A r) :
    whole (n-1) (series L V w z) = L (marked V n w) z := by
  rw [whole,Nat.sub_add_cancel hn,marked,map_sum,Finset.sum_apply,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => by rw [series,coeff_mk]

omit [Fintype A] in
theorem field_model (L : H →ₗ[ℝ] Test A r) (V : E → ℕ → H)
    (hV : ∀ i, Graded i (fun w => V w i)) (hk : k < n)
    (T : FormalMultilinearSeries ℝ E E) (x : E) (z : Word A r) :
    Models k (n^2) T x (fun w => series L V w z)
      (fun t => L (marked V n (Coordinate.curve n T x t)) z) :=
  (Models.read (show k ≤ n-1 by omega) (Nat.sub_le ..) (field_grade L V hV z) T x).congr
    (fun _ => rfl) (fun _ => field_sum L V (by omega) _ z)

theorem observed (R : Row A s) (P : E → ℕ → Row A s)
    (hP : ∀ i, Graded (i+1) (fun w => P w i))
    (L : H →ₗ[ℝ] Test A r) (V : E → ℕ → H)
    (hV : ∀ i, Graded i (fun w => V w i)) (hk : k < n)
    (hT : T 0 = 0) (x : E) (hn : r ≤ s) (f : Test A r) :
    Models k (n^2+n^2+n^2) T x
      (fun w => Insert.pair (fun g => Advance.weighted R (P w) (crop hn g)) f (series L V w))
      (fun t => covariance (row R P n (Coordinate.curve n T x t)) hn f (L (marked V n (Coordinate.curve n T x t)))) :=
  pair (R := R) (P := P) (U := fun t => row R P n (Coordinate.curve n T x t))
    (G₀ := series L V) (V := fun t => L (marked V n (Coordinate.curve n T x t))) hn hT
    (row_model R P hP hk.le T x) (field_model L V hV hk T x) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
