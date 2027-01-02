module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Limit

/-! Only the second word is moved. Distinct hemispheres forbid collisions between the two sides, even at the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Finset Network Network.Flow Network.Flow.Mark Spherical Filter
open scoped Classical Topology

variable {κ α ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']
    {F : Frame κ} {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {a : Filter α}

theorem two_words (u : ι → Leg) (x : ι' → Leg) :
    product (Sum.elim u x) = product u * product x := by
  rw [product,Fintype.prod_sum_type]
  rfl

theorem limit_pair {u : ι → Leg} {f : α → ι' → Leg} {x : ι' → Leg}
    (h : ∀ i, Follows a (fun t => f t i) (x i))
    (hc : ∀ i j, (x i).1 = (x j).1 → ∀ᶠ t in a, (f t i).1 = (f t j).1)
    (hd : ∀ i j, (u i).1 ≠ (x j).1) :
    Tendsto (fun t => p.L (product u * product (f t))) a
      (𝓝 (p.L (product u * product x))) := by
  simp_rw [← two_words]
  refine limit p ?_ ?_
  · rintro (i|i)
    · exact Follows.const _
    exact h i
  rintro (i|i) (j|j) he
  · exact .of_forall fun _ => he
  · exact (hd i j he).elim
  · exact (hd j i he.symm).elim
  exact hc i j he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
