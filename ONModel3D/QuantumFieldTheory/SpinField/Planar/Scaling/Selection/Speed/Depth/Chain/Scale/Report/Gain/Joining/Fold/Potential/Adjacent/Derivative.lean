module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pull
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Relate vector valued interpolation to differentiation along a line and a detector curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset Module
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract extract_sum)
open Perturb (line slope)
open scoped Classical

variable {X F I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m d : ℕ} {f : ℝ → F} {P : X → F}

theorem monomial (k : ℕ) (v : F) :
    HasDerivAt (fun t : ℝ => t^k • v) (if k = 1 then v else 0) 0 := by
  have h := (hasDerivAt_pow k (0:ℝ)).smul_const v
  cases k with
  | zero => simpa using h
  | succ k =>
    cases k with
    | zero => simpa using h
    | succ k => simpa using h

theorem Curve.derivative (h : Curve n f) : HasDerivAt f (extract n 1 f) 0 := by
  have he := funext h.entries
  have h₁ : ∀ i : Fin (n+1), i.val ≤ n := fun i => Nat.le_of_lt_succ i.isLt
  rw [he,extract_sum h₁,sum_filter]
  exact HasDerivAt.fun_sum fun i _ => monomial i.val (extract n i.val f)

theorem ray (x v : X) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa only [one_smul,id_eq] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

variable [FiniteDimensional ℝ X] [Fintype I] (B : Basis I ℝ X)

include B in
theorem smooth (h : Form d P) (x : X) : DifferentiableAt ℝ P x := by
  obtain ⟨L,hL⟩ := h B
  have he (y : X) : P y = ∑ w, (∏ j, B.repr y (w j)) • L w := by
    simpa only [B.sum_repr] using hL (B.repr y)
  rw [funext he]
  refine DifferentiableAt.fun_sum fun w _ => DifferentiableAt.smul_const ?_ _
  suffices ∀ S : Finset (Fin d), DifferentiableAt ℝ
      (fun y => ∏ j ∈ S, B.repr y (w j)) x from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (differentiableAt_const (c := (1:ℝ)))
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (B.coord (w i)).toContinuousLinearMap.differentiableAt.mul ih

include B in
theorem slope_apply (h : Form d P) (x v : X) :
    slope d P x v = fderiv ℝ P x v :=
  (Curve.line h x v le_rfl).derivative.unique
    ((smooth B h x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray x v) (by simp))

theorem chain {g : ℝ → X} (h : Form d P) (hg : Curve n g) (hd : d*n ≤ m) :
    extract m 1 (fun t => P (g t)) =
      ∑ i, B.repr (extract n 1 g) i • slope d P (g 0) (B i) := by
  have he := (hg.map h hd).derivative.unique
    ((smooth B h (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg.derivative)
  rw [he]
  conv_lhs => rw [← B.sum_repr (extract n 1 g),map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,slope_apply B h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
