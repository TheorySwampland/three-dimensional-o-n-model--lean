module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse

/-! The weight at a site is read by restricting the fibers of
the projection to components meeting that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

open Shield.Frontier.Letter (Attached Anchored)
variable {w : I → ℝ} {R t : Finset I}

variable {J : Type} {H : Gas X} {T : Finset (Finset X)}
    {V : Finset J} {P : J → Finset X} {π : J → Finset I}
    {l : J → ℕ} {v : J → ℝ}

theorem fiber_sum {π : J → I} (h : ∀ j ∈ V, π j ∈ S) (x : X) (cost : J → ℝ) :
    ∑ t ∈ S with x ∈ U t, ∑ j ∈ fiber V π t, cost j =
      ∑ j ∈ V with x ∈ U (π j), cost j := by
  let X₀ := (S).filter fun t => x ∈ U t
  let Y := V.filter fun j => x ∈ U (π j)
  have hp : ∀ j ∈ Y, π j ∈ X₀ := fun j hj =>
    mem_filter.mpr ⟨h j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hp cost)
  refine sum_congr rfl fun t ht => sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [fiber,Y,mem_filter]
  exact ⟨fun e => ⟨⟨e.1,e.2.symm ▸ (mem_filter.mp ht).2⟩,e.2⟩,
    fun e => ⟨e.1.1,e.2⟩⟩

theorem Budget.assign (h : Budget G S U d w B)
    (hv : ∀ j ∈ V, π j ∈ pieces G S) (hn : ∀ j, 0 ≤ v j)
    (hs : ∀ j ∈ V, P j ⊆ (π j).biUnion U)
    (hp : ∀ t ∈ pieces G S, ∑ j ∈ fiber V π t, v j * exp (2*(l j:ℝ)) ≤
      componentCost w d t) (x : X) :
    ∑ j ∈ V with x ∈ P j, v j * exp (2*(l j:ℝ)) ≤ 2*B := by
  refine le_trans ?_ ((sum_le_sum (s := (pieces G S).filter fun t => x ∈ t.biUnion U)
    (fun t ht => hp t (mem_filter.mp ht).1)).trans (h.anchor x))
  rw [fiber_sum (U := fun t => t.biUnion U) hv]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ =>
    mul_nonneg (hn _) (Real.exp_pos _).le
  intro j hj
  obtain ⟨hj,hx⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,hs j hj hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
