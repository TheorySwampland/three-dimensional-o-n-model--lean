module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Expand letter factors in a full, uncompressed child product.
The equality is algebraic and does not require positivity or any
independence of the resulting word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset
open scoped Classical

variable {I J A E : Type} [Fintype I] [Fintype J] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ContinuousMultilinearMap ℝ (fun _ : I => E) ℝ) (U : I → A → E)

def row (w : I → A) := P (fun i => U i (w i))

def mix (V : A → E) (a : A → ℝ) := ∑ x, a x • V x

def localize (f : J → I) (a : J → A → ℝ) (i : I) (x : A) :=
  ∏ j, if f j = i then a j x else 1

theorem expand (a : I → A → ℝ) :
    ∑ w, row P U w * ∏ i, a i (w i) = P (fun i => mix (U i) (a i)) := by
  unfold mix
  rw [ContinuousMultilinearMap.map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [P.map_smul_univ (fun i => a i (w i)) (fun i => U i (w i)),smul_eq_mul,mul_comm]
  rfl

variable (f : J → I) (a : J → A → ℝ)

omit [Fintype A] in
theorem localize_prod (w : I → A) :
    ∏ i, localize f a i (w i) = ∏ j, a j (w (f j)) := by
  unfold localize
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_eq_single (f j),ite_eq_left rfl]
  · exact fun i _ h => ite_eq_right (Ne.symm h)
  simp

theorem place :
    ∑ w, row P U w * ∏ j, a j (w (f j)) =
      P (fun i => mix (U i) (localize f a i)) := by
  simp_rw [← localize_prod f a]
  exact expand P U _

omit [Fintype I] [Fintype A] in
theorem localize_at (hf : Function.Injective f) (j : J) :
    localize f a (f j) = a j := by
  funext x
  unfold localize
  rw [prod_eq_single j,ite_eq_left rfl]
  · exact fun i _ h => ite_eq_right (hf.ne h)
  simp

omit [Fintype I] in
theorem localize_off {i : I} (hi : i ∉ Set.range f) :
    mix (U i) (localize f a i) = ∑ x, U i x := by
  refine sum_congr rfl fun x _ => ?_
  have he : localize f a i x = 1 := prod_eq_one (fun j _ => ite_eq_right (fun h => hi ⟨j,h⟩))
  rw [he,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
