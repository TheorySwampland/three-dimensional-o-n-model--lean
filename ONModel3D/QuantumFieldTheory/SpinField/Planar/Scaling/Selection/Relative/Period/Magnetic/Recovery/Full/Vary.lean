module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Expand

/-! Linearize one jet input with all remaining inputs on analytic arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (Jet)
open Local (multiply)
open Power (evaluate_pure)
open Finset
open scoped Classical

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ}
    (i : Fin k) (T : Y →L[ℝ] ℝ) (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (U : Fin k → Values n X)

theorem pair_one (v : Values n Y) : pair (Power.pure 1 T) v = evaluate v T := by
  rw [pair_sum]
  simp only [testAt,evaluate_pure,ContinuousLinearMap.apply_apply,smul_mul_assoc,one_mul]
  rfl

theorem read_row (D : Values n X) :
    evaluate (multiply n f (Function.update U i D)) T =
      ∑ w : {l // l ≠ i} → Index n,
        evaluate D (T.comp (f.toContinuousLinearMap (choose i U w) i)) * rest i w := by
  rw [← pair_one,row_sum i]
  refine sum_congr rfl fun w _ => ?_
  have hc : choose i (Function.update U i D) w = choose i U w := by
    funext l
    by_cases hl : l = i <;> simp [choose,hl]
  simp only [hc,testAt,evaluate_pure,ContinuousLinearMap.apply_apply,smul_mul_assoc,
    one_mul,Function.update_self]
  rfl

theorem varying (D : Values n X) :
    evaluate (multiply n f (Function.update U i D)) T =
      ∑ j, evaluate (multiply n f (Function.update U i (Power.pure 1 (D j)))) T * basis n j := by
  simp only [read_row,evaluate_pure,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [evaluate,Finset.sum_mul,smul_mul_assoc,one_mul]
  exact sum_congr rfl fun j _ => congrArg (_ • ·) (mul_comm _ _)

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries
open Magnetic.Germ (specialize formal)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [CompleteSpace X] [CompleteSpace Y]
    {Z : ι → MvPowerSeries ι ℝ} {M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (x : Fin k → (ι → ℝ) → X) (hx : ∀ l, AnalyticAt ℝ (x l) 0)

include hx

omit [DecidableEq ι] [CompleteSpace X] [CompleteSpace Y] in
theorem replace_analytic (d : X) :
    AnalyticAt ℝ (fun z => f (Function.update (fun l => x l z) i d)) 0 := by
  refine f.analyticAt.comp (AnalyticAt.pi (f := fun l z =>
    Function.update (fun t => x t z) i d l) ?_)
  intro l
  by_cases h : l = i
  · subst l
    simp only [Function.update_self]
    exact analyticAt_const
  simp only [Function.update_of_ne h]
  exact hx l

theorem replaced (d : X) :
    multiply n f (Function.update (fun l => expand hn ψ (x l)) i (Power.pure 1 d)) =
      expand hn ψ (fun z => f (Function.update (fun l => x l z) i d)) := by
  let y := Function.update x i (fun _ => d)
  have hy : ∀ l, AnalyticAt ℝ (y l) 0 := by
    intro l
    by_cases h : l = i
    · subst l
      rw [show y i = _ from Function.update_self ..]
      exact analyticAt_const
    simp only [y,Function.update_of_ne h]
    exact hx l
  have he : Function.update (fun l => expand hn ψ (x l)) i (Power.pure 1 d) =
      fun l => expand hn ψ (y l) := by
    funext l
    by_cases h : l = i <;> simp [y,h,expand_const]
  rw [he,Local.multiply_expand hn ψ f y hy]
  refine congrArg (expand hn ψ) (funext fun z => congrArg f (funext fun l => ?_))
  by_cases h : l = i <;> simp [y,h]

theorem varying_jet (D : Values n X) :
    evaluate (multiply n f (Function.update (fun l => expand hn ψ (x l)) i D)) T =
      ∑ j, specialize ψ (formal (fun z => T (f (Function.update (fun l => x l z) i (D j))))) *
        basis n j := by
  rw [varying]
  refine sum_congr rfl fun j _ => ?_
  rw [replaced i f hn ψ x hx,evaluate_expand hn ψ (replace_analytic i f x hx _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
