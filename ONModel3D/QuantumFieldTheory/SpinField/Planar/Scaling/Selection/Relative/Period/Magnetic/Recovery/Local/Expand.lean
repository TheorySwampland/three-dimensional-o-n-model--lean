module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Curry


/-! Evaluation of an analytic multilinear germ on the finite
coefficient algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Magnetic.Germ (specialize formal)
open MvPowerSeries Module Finset
open scoped Classical

variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    [Fintype ι] [DecidableEq ι] {k n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)

theorem multiply_zero (f : (Fin 0 → X) → Y) (x : Fin 0 → (ι → ℝ) → X) :
    multiply n f (fun i => expand hn ψ (x i)) =
      expand hn ψ (fun z => f (fun i => x i z)) := by
  have he : (fun z => f (fun i => x i z)) = (fun _ : ι → ℝ => f Fin.elim0) :=
    funext fun _ => congrArg f (Subsingleton.elim _ _)
  refine expand_ext fun T => ?_
  rw [he,evaluate_expand hn ψ analyticAt_const,evaluate_multiply,Fintype.sum_unique]
  have hf := Recovery.constant ψ (T (f Fin.elim0)) 1
  rw [mul_one] at hf
  rw [show (fun i => expand hn ψ (x i) ((default : Fin 0 → Index n) i)) = Fin.elim0 from Subsingleton.elim _ _]
  simp only [factor,Finset.univ_eq_empty,Finset.prod_empty]
  exact hf.symm

theorem multiply_expand (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (x : Fin k → (ι → ℝ) → X) (hx : ∀ i, AnalyticAt ℝ (x i) 0) :
    multiply n f (fun i => expand hn ψ (x i)) =
      expand hn ψ (fun z => f (fun i => x i z)) := by
  induction k generalizing Y with
  | zero => exact multiply_zero hn ψ f x
  | succ k ih =>
    let y (i : Fin k) := x i.castSucc
    have hy : ∀ i, AnalyticAt ℝ (y i) 0 := fun i => hx _
    have hf : AnalyticAt ℝ (fun z => f.curryRight (fun i => y i z)) 0 :=
      f.curryRight.analyticAt.comp (AnalyticAt.pi hy)
    rw [multiply_right,ih f.curryRight y hy,apply_expand hn ψ hf (hx _)]
    refine congrArg (expand hn ψ) (funext fun z => ?_)
    rw [ContinuousMultilinearMap.curryRight_apply]
    exact congrArg f (Fin.snoc_init_self (fun i => x i z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
