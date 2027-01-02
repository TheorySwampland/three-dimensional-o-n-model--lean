module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Field
import Mathlib.Tactic.Ring

/-! The weighted formal pull is sampled on the same physical detector curve as the base point and its velocity. -/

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

open Module
variable {I : Type} [Fintype I] (B : Basis I ℝ E)

theorem pull (T : FormalMultilinearSeries ℝ E E) (x ξ : E) {u : I → E → Direction}
    {f : I → ℝ → ℝ} (hk : k < n)
    (hu : ∀ i, Models k (n^2+n^2+n^2) T x (u i) (f i)) :
    Fits k ((2*n)^2) (Lag.pull B T u x ξ)
      (fun t => ∑ i, B.repr (velocity T n x ξ t) i * f i t) := by
  let h (i : I) := (hu i).2.mul (component B T x ξ i hk)
  have ht := Fits.sum (T := univ)
    (V := fun i => replace T (u i) x * Word.Profile.ray (Lag.component B T i ξ) x)
    (u := fun i t => f i t * B.repr (velocity T n x ξ t) i) (fun i _ => h i)
  exact (ht.mono le_rfl (show n^2+n^2+n^2+n^2 ≤ (2*n)^2 by exact (by ring : n^2+n^2+n^2+n^2 = (2*n)^2).le)).congr
    (fun _ _ => rfl) (fun _ => sum_congr rfl fun _ _ => mul_comm _ _)

theorem push (x : E) (h : Models k (n^2+n^2+n^2) (FormalMultilinearSeries.id ℝ E 0) x u f) :
    Fits k ((2*n)^2) (u x) f :=
  h.identity.mono le_rfl ((Nat.le_add_right _ (n^2)).trans_eq (by ring))

omit [FiniteDimensional ℝ E] in
theorem position (T : FormalMultilinearSeries ℝ E E) (n : ℕ)
    (x : E) (t c : ℝ) :
    Coordinate.curve n T (c • x) t = Coordinate.curve n T x (t*c) := by
  refine sum_congr rfl fun i _ => ?_
  rw [(T (i.val+1)).map_smul_univ (fun _ => c) (fun _ => x)]
  simp only [prod_const,card_univ,Fintype.card_fin,smul_smul,mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
