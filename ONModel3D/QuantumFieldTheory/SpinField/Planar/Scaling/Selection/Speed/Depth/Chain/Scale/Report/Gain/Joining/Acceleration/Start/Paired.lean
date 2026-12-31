module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Operation
import Mathlib.Algebra.BigOperators.Intervals

/-! A single differentiated read consists of differentiating the
explicit coefficients and inserting in the remaining graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset
open scoped Classical

variable {G V : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Operation G} {r k m n l : ℕ} {T : ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → G}

namespace Operation

structure Paired (D : Operation G) (r : ℕ) (T : ℕ → ℕ → G →ₗ[ℝ] ℝ) : Prop where
  relax : ∀ k < r, ∀ m x, T (k+1) m (D.relax k x) = T k m x
  insert : ∀ k < r, ∀ m x,
    (∑ i ∈ range (m+1), T (k+1) (m-i) (D.insert k i x)) = ((m+1:ℕ):ℝ) * T k (m+1) x

def readJet (T : ℕ → ℕ → G →ₗ[ℝ] ℝ) (P : ℕ → ℕ → G) (k m : ℕ) :=
  ∑ i ∈ range (m+1), T k (m-i) (P k i)

theorem Paired.terms (h : D.Paired r T) (P : ℕ → ℕ → G) (hk : k < r) (m : ℕ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (i+1), T (k+1) (m-i) (D.insert k j (P k (i-j)))) =
      ∑ i ∈ range (m+1), ((m-i+1:ℕ):ℝ) * T k (m-i+1) (P k i) := by
  let u := fun i j => T (k+1) (m-i-j) (D.insert k j (P k i))
  refine Eq.trans ?_ ((sum_range_diag_flip (m+1) u).trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold u
    rw [show i+1-1-j = i-j by omega,show i-(i-j) = j by omega,show m-j-(i-j) = m-i by omega]
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  rw [show m+1-i = m-i+1 by omega]
  exact h.insert k hk _ _

end Operation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
