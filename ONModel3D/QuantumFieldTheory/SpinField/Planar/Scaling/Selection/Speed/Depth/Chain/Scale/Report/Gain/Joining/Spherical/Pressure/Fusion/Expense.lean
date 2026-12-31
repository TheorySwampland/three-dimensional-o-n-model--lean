module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Packet

/-! The first grouping supplies the budget for the second. In
particular a fixed output cell costs at most four times the initial
budget, independently of the number of labels. -/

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

theorem rooted (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ B) (hB : B ≤ 1)
    (h : ∀ x, ∑ i ∈ S with x ∈ U i, w i * exp (2*(d i:ℝ)) ≤ B)
    (hc : ∀ i ∈ S, ∀ j ∈ S, G.clash i j → ∃ x ∈ U i, ∃ y ∈ N x, y ∈ U j)
    (hn : ∀ x, (N x).card * B ≤ 1) (hd : ∀ i ∈ S, (U i).card ≤ d i) :
    Budget G S U d w B := by
  refine ⟨hw,hb,hB,h,fun i hi => ⟨(U i).biUnion N,?_,?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hb).trans ?_
    rw [Nat.cast_sum,sum_mul]
    refine (sum_le_sum fun x _ => hn x).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (Nat.cast_le (α := ℝ)).mpr (hd i hi)
  intro j hj he
  obtain ⟨x,hx,y,hy,hu⟩ := hc i hi j hj he
  exact ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩,hu⟩

theorem Registration.expense (r : Registration (blocks G) (pieces G S) H T J)
    (h : Budget G S U d w B) (hB : 2*B ≤ 1)
    (hv : ∀ j, 0 ≤ v j) (hs : ∀ j ∈ r.domain, r.site j ⊆ (r.label j).biUnion U)
    (hp : ∀ t ∈ pieces G S, ∑ j ∈ fiber r.domain r.label t,
      v j * exp (2*(l j:ℝ)) ≤ componentCost w d t)
    (hc : ∀ x y, H.clash x y → y ∈ N x)
    (hn : ∀ x, (N x).card * (2*B) ≤ 1)
    (hd : ∀ i ∈ r.domain, (r.site i).card ≤ l i)
    (Z : J → A) (Y : Finset X → A →+ E)
    (hz : ∀ t ∈ sets H r.domain r.site,
      (lift (blocks G) r.label).Allowed t →
      ‖Y (t.biUnion r.site) (∏ j ∈ t, Z j)‖ ≤ componentCost v l t)
    (x : X) : ∑ s ∈ T with x ∈ s, ‖Y s (r.result Z s)‖ ≤ 2*(2*B) := by
  refine r.result_bound (rooted hv (mul_nonneg zero_le_two h.lower) hB
    (h.assign r.inside hv hs hp) ?_ hn hd) Z Y hz x
  intro i hi j _ he
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := r.place.occupied i hi
    exact ⟨x,hx,x,hc x x (H.self _),hx⟩
  by_contra he'
  exact he fun x hx y hy hxy => he' ⟨x,hx,y,hc _ _ hxy,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
