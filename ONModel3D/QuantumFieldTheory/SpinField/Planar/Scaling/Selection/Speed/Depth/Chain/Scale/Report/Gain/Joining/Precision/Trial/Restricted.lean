module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Product

/-! Read all children but pin just an embedded subword. Summing
the other letters leaves their common total in the multilinear map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Function
open Joining.Seed.Extract (fixed fixed_eq)
open scoped Classical

variable {I J L A E G : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : ContinuousMultilinearMap ℝ (fun _ : I => E) G) (U : A → E) (e : J ↪ I)
    {v : E} (h : ∑ a, U a = v)

include h

omit [Fintype I] [DecidableEq J] in
theorem input (x : J → A) (i : I) :
    ∑ a, Joining.Seed.Extract.fixed e (fun _ _ => 1) x i a • U a =
      extend e (U ∘ x) (fun _ => v) i := by
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [e.injective.extend_apply]
    simp [Joining.Seed.Extract.fixed,ite_smul]
  rw [Function.extend_apply' _ _ _ hi]
  have ha (a : A) : ∀ k, e k = i → a = x k := fun k hk => (hi ⟨k,hk⟩).elim
  refine Eq.trans ?_ h
  refine sum_congr rfl fun a _ => ?_
  unfold Joining.Seed.Extract.fixed
  rw [ite_eq_left (ha a),one_smul]

omit [DecidableEq J] in
theorem restricted (x : J → A) :
    ∑ y : I → A, (if y ∘ e = x then P (U ∘ y) else 0) =
      P (extend e (U ∘ x) (fun _ => v)) := by
  rw [← funext (input U e h x),P.map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [P.map_smul_univ (fun i => Joining.Seed.Extract.fixed e (fun _ _ => 1) x i (y i)) (fun i => U (y i)),
    Joining.Seed.Extract.fixed_eq,prod_const_one,ite_smul,one_smul,zero_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
