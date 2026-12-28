module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action

/-!
# Finite coordinate expressions for magnetic differential operators

A coordinate expression uses finite sums of derivatives with smooth
weights. The product rule keeps this class closed under another
coordinate derivative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical Filter QFTInfra.Foundation Metric
open Construction Construction.Difference
open scoped Topology ContDiff


variable {m : ℕ} {F : Config 2 m → ℝ} {y : Config 2 m}

inductive Expr (m : ℕ) where
  | term (I : List (Fin m × Fin 3))
  | add (P Q : Expr m)
  | mul (a : Config 2 m → ℝ) (ha : ContDiff ℝ ∞ a) (P : Expr m)
  | sum {k : ℕ} (P : Fin k → Expr m)

namespace Expr

def eval : Expr m → (Config 2 m → ℝ) → Config 2 m → ℝ
  | .term I, F, y => derivatives I F y
  | .add P Q, F, y => P.eval F y + Q.eval F y
  | .mul a _ P, F, y => a y * P.eval F y
  | .sum P, F, y => ∑ i, (P i).eval F y

def axis (p : Fin m × Fin 3) : Config 2 m := Pi.single p.1 (Pi.single p.2 1)

def step (p : Fin m × Fin 3) : Expr m → Expr m
  | .term I => .term (p::I)
  | .add P Q => .add (step p P) (step p Q)
  | .mul a ha P =>
    .add (.mul (fun y => fderiv ℝ a y (axis p))
      ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) P)
      (.mul a ha (step p P))
  | .sum P => .sum (fun i => step p (P i))

theorem differentiable (P : Expr m) (h : AnalyticAt ℝ F y) :
    DifferentiableAt ℝ (P.eval F) y := by
  induction P with
  | term I => exact (analytic_derivatives h I).differentiableAt
  | add P Q ih ig => exact ih.add ig
  | mul a ha P ih => exact (ha.differentiable (by simp) y).mul ih
  | sum P ih => exact DifferentiableAt.fun_sum fun i _ => ih i

theorem step_eval (P : Expr m) (h : AnalyticAt ℝ F y) (p : Fin m × Fin 3) :
    (P.step p).eval F y = fderiv ℝ (P.eval F) y (axis p) := by
  induction P with
  | term I => rfl
  | add P Q ih ig =>
    rw [step, eval, ih, ig]
    exact (congrArg (fun L : Config 2 m →L[ℝ] ℝ => L (axis p))
      (fderiv_fun_add (P.differentiable h) (Q.differentiable h))).symm
  | mul a ha P ih =>
    change _ = fderiv ℝ (fun x => a x * P.eval F x) y (axis p)
    rw [step, eval, eval, eval, ih, fderiv_fun_mul (ha.differentiable (by simp) y)
      (P.differentiable h)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  | sum P ih =>
    change _ = fderiv ℝ (fun x => ∑ i, (P i).eval F x) y (axis p)
    rw [step, eval, fderiv_fun_sum (fun i _ => (P i).differentiable h), sum_apply]
    exact Finset.sum_congr rfl fun i _ => ih i

theorem tendsto_eval (P : Expr m) {ι : Type*} {f : Filter ι}
    {G : ι → Config 2 m → ℝ} {u : ι → Config 2 m} (hu : Tendsto u f (𝓝 y))
    (hg : ∀ I, Tendsto (fun j => derivatives I (G j) (u j)) f (𝓝 (derivatives I F y))) :
    Tendsto (fun j => P.eval (G j) (u j)) f (𝓝 (P.eval F y)) := by
  induction P with
  | term I => exact hg I
  | add P Q ih ig => exact ih.add ig
  | mul a ha P ih => exact ((ha.continuous.tendsto _).comp hu).mul ih
  | sum P ih => exact tendsto_finsetSum Finset.univ fun i _ => ih i

end Expr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
