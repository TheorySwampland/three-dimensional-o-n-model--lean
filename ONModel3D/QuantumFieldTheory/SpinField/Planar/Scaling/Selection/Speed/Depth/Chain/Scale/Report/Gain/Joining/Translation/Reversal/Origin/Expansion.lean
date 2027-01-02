module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Activity

/-! Expand the prescribed multilinear word over activation subsets. The power is paid once for every selected site, with no factor for a passive letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset
open scoped Classical

variable {X : Finset Site} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem expand (O : ContinuousMultilinearMap ℝ (fun _ : ↥X => E) ℝ)
    (t : ℝ) (a b : ↥X → E) :
    O (fun i => b i + t • a i) =
      ∑ S ∈ X.powerset, t^S.card * O (fun i => if i.val ∈ S then a i else b i) := by
  rw [show (fun i => b i + t • a i) = (fun i => t • a i) + b from
    funext fun i => add_comm _ _,O.map_add_univ]
  refine sum_bij (fun S _ => S.image Subtype.val) ?_ ?_ ?_ ?_
  · intro S _
    refine mem_powerset.mpr fun i hi => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · exact fun _ _ _ _ h => image_injective Subtype.val_injective h
  · intro S hS
    refine ⟨univ.filter fun i : ↥X => i.val ∈ S,mem_univ _,?_⟩
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro hi
    exact mem_image.mpr ⟨⟨i,mem_powerset.mp hS hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  intro S _
  have he : S.piecewise (fun i => t • a i) b = fun i =>
      (if i ∈ S then t else 1) •
        (if i.val ∈ S.image Subtype.val then a i else b i) := by
    funext i
    have hm : i.val ∈ S.image Subtype.val ↔ i ∈ S :=
      ⟨fun h => by
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact (show j = i from Subtype.ext he) ▸ hj,fun h => mem_image_of_mem _ h⟩
    by_cases hi : i ∈ S <;> simp [piecewise,hm,hi]
  rw [he,ContinuousMultilinearMap.map_smul_univ,prod_ite_mem univ S (fun _ => t),
    univ_inter,prod_const,smul_eq_mul,card_image_of_injective _ Subtype.val_injective]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
