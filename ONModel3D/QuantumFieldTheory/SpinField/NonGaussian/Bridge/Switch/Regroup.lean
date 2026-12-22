module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Shuffle
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Reorder the nonnegative expansion by the number of disclosed copies
and sum the residual graph first. The outer sum still carries precisely
one factor of the inverse squared vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open Finset StatisticalMechanics.PhaseDiagram XY

private theorem hasSum_of_antidiagonal {f : ℕ × ℕ → ℝ} {s : ℝ}
    (hf : 0 ≤ f) (hs : HasSum (fun n => ∑ p ∈ antidiagonal n, f p) s) : HasSum f s := by
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ :=
    HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hh (n : ℕ) : HasSum (fun k : ↥(antidiagonal n) => (f ∘ e) ⟨n,k⟩)
      (∑ p ∈ antidiagonal n, f p) := by
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype _
  apply e.hasSum_iff.mp
  refine hs.sigma_of_hasSum hh ?_
  rw [summable_sigma_of_nonneg (f := f ∘ e) (fun p => hf (e p))]
  refine ⟨fun n => (hh n).summable,?_⟩
  simp only [fun n => (hh n).tsum_eq]
  exact hs.summable

variable {I E : Type} [Fintype E] {g : Graph I E} {J : E → ℝ}

theorem layer_nonneg (g : Graph I E) (hJ : ∀ e, 0 ≤ J e)
    {F : List (I × I) → ℝ} (hF : ∀ l, 0 ≤ F l)
    (n : ℕ) (l : List (I × I)) : 0 ≤ layer g J F n l := by
  induction n generalizing l with
  | zero => exact hF l
  | succ n ih => exact sum_nonneg fun e _ => mul_nonneg (mul_nonneg zero_le_two (hJ e)) (ih _)

theorem hasSum_layer (g : Graph I E) (J : E → ℝ) {α : Type*} {F : List (I × I) → α → ℝ}
    {Z : List (I × I) → ℝ} (h : ∀ l, HasSum (F l) (Z l)) (k : ℕ) (d : List (I × I)) :
    HasSum (fun n => layer g J (fun l => F l n) k d) (layer g J Z k d) := by
  induction k generalizing d with
  | zero => exact h d
  | succ k ih =>
    simp only [layer]
    exact hasSum_sum (s := univ) fun e _ => (ih _).mul_left (2 * J e)

variable [Fintype I]

theorem Mass.regroup {F : List (I × I) → List (I × I) → ℝ} {Z : List (I × I) → ℝ} {s : ℝ}
    (hm : Mass g J (fun l => Loop.split l F) s) (hJ : ∀ e, 0 ≤ J e)
    (hF : ∀ d r, 0 ≤ F d r)
    (hZ : ∀ d, HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J (F d) n []) (Z d)) :
    Mass g J Z s := by
  let f := fun p : ℕ × ℕ => (p.1.factorial : ℝ)⁻¹ *
    ((p.2.factorial : ℝ)⁻¹ * doubleLayer g J F p.1 p.2) / partition g.charge J 1 ^ 2
  have hf : 0 ≤ f := by
    intro p
    have hp : 0 ≤ doubleLayer g J F p.1 p.2 :=
      layer_nonneg g hJ (fun d => layer_nonneg g hJ (hF d) p.2 []) p.1 []
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hp)) (sq_nonneg _)
  have hs : HasSum f s := by
    apply hasSum_of_antidiagonal hf
    unfold Mass at hm
    simpa only [divided_layer_split,Finset.sum_div,f] using hm
  refine hs.prod_fiberwise (g := fun k : ℕ =>
    (k.factorial : ℝ)⁻¹ * layer g J Z k [] / partition g.charge J 1 ^ 2) ?_
  intro k
  have ht := hasSum_layer g J hZ k []
  simp only [layer_const_mul] at ht
  exact (ht.mul_left _).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
