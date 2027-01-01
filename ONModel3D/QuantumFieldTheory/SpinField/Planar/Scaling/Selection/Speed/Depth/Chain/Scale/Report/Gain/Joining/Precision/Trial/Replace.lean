module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Product
import Mathlib.Tactic.Ring

/-! Apply the exterior equivalence of a selected probe at one
site at a time. During this argument all the other letter graphs
remain present in the joint test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {I A W : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype W]
    {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem replace_all (O : ContinuousMultilinearMap ℝ E ℝ) (x y : ∀ i, E i)
    (h : ∀ z i, O.toContinuousLinearMap z i (x i) = O.toContinuousLinearMap z i (y i)) :
    O x = O y := by
  let v := fun (s : Finset I) (i : I) => if i ∈ s then y i else x i
  have he (s : Finset I) : O x = O (v s) := by
    induction s using Finset.induction_on with
    | empty => simp [v]
    | @insert i s hi ih =>
      have hx : Function.update (v s) i (x i) = v s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [v,hi]
        rw [Function.update_of_ne hj]
      have hy : Function.update (v s) i (y i) = v (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [v]
        rw [Function.update_of_ne hj]
        simp only [v,mem_insert,hj,false_or]
      have ho : O (Function.update (v s) i (x i)) = O (Function.update (v s) i (y i)) :=
        h _ _
      rw [hx,hy] at ho
      exact ih.trans ho
  simpa [v] using he univ

variable (O : ContinuousMultilinearMap ℝ E ℝ)
    (K : W → Law A) (q : ∀ i, W → E i)
    (f : I → W → ℝ) (G : ∀ i, A → E i)

def represents :=
  ∀ z i a, O.toContinuousLinearMap z i (G i a) =
    ∑ w, O.toContinuousLinearMap z i (q i w) * f i w * (K w).mass a

theorem paired_eq (hr : represents O K q f G) (a : I → A) :
    O (fun i => G i (a i)) = O (fun i => raw q f K i (a i)) := by
  refine replace_all O _ _ fun z i => ?_
  rw [hr,raw,map_sum]
  exact sum_congr rfl fun w _ => by rw [map_smul,smul_eq_mul]; ring

theorem paired_value (hr : represents O K q f G) (g : (I → A) → ℝ) :
    (∑ a, O (fun i => G i (a i)) * g a) =
      ∑ w : I → W, O (fun i => q i (w i)) * (∏ i, f i (w i)) *
        (Law.array (fun i => K (w i))).mean g := by
  simp_rw [paired_eq O K q f G hr]
  exact raw_value O q _ K g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
