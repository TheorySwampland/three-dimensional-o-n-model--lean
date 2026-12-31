module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Record

/-! Sum the norms of the decoded parent components. The decoder
may include the support-dependent weight. -/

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

variable {A E : Type} [CommSemiring A] [NormedAddCommGroup E]

theorem fiber_entry {V : Finset I} {π : I → J} {i : I} {j : J} (hi : i ∈ fiber V π j) :
    i ∈ V ∧ π i = j := mem_filter.mp hi

theorem packet (h : Budget G S U d w B)
    (hm : ∀ t ∈ pieces G S, t.biUnion U ∈ T)
    (Z : Finset I → A) (Y : Finset X → A →+ E)
    (hz : ∀ t ∈ pieces G S, ‖Y (t.biUnion U) (Z t)‖ ≤ componentCost w d t)
    (x : X) :
    ∑ s ∈ T with x ∈ s, ‖Y s (Translation.Vacuum.fold (pieces G S)
      (fun t => t.biUnion U) Z s)‖ ≤ 2*B := by
  have he := fiber_sum (U := fun s => s) hm x (componentCost w d)
  refine le_trans ?_ (he.le.trans (h.anchor x))
  refine sum_le_sum fun s _ => ?_
  rw [Translation.Vacuum.fold,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  obtain ⟨hs,rfl⟩ := fiber_entry ht
  exact hz t hs

namespace Registration

variable (r : Registration (blocks G) (pieces G S) H T J)

theorem result_bound
    (h : Budget (touch H r.site) r.domain r.site l v B)
    (Z : J → A) (Y : Finset X → A →+ E)
    (hz : ∀ t ∈ sets H r.domain r.site,
      (lift (blocks G) r.label).Allowed t →
      ‖Y (t.biUnion r.site) (∏ j ∈ t, Z j)‖ ≤ componentCost v l t)
    (x : X) : ∑ s ∈ T with x ∈ s, ‖Y s (r.result Z s)‖ ≤ 2*B := by
  refine packet h r.support (compatibleProduct (lift (blocks G) r.label) Z) Y ?_ x
  intro t ht
  unfold compatibleProduct
  split
  · exact hz t ht ‹_›
  rw [map_zero,norm_zero]
  exact mul_nonneg (prod_nonneg fun j _ => h.nonneg j) (Real.exp_pos _).le

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
