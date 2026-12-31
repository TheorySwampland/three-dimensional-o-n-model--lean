module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Root

/-! A single occupied site controls the sum over all connected
families touching it, keeping one exponential in the degree. -/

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

structure Budget (G : Gas I) (S : Finset I) (U : I → Finset X)
    (d : I → ℕ) (w : I → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  lower : 0 ≤ B
  upper : B ≤ 1
  bound : ∀ x, ∑ i ∈ S with x ∈ U i, w i * exp (2*(d i:ℝ)) ≤ B
  reach : ∀ i ∈ S, ∃ T : Finset X, T.card * B ≤ d i ∧
    ∀ j ∈ S, G.clash i j → ∃ x ∈ T, x ∈ U j

theorem Budget.anchor (h : Budget G S U d w B) (x : X) :
    ∑ t ∈ pieces G S with x ∈ t.biUnion U, componentCost w d t ≤ 2*B := by
  let R := S.filter fun i => x ∈ U i
  have hr (i : I) : ∃ T : Finset X, ∀ _ : i ∈ S, T.card * B ≤ d i ∧
      ∀ j ∈ G.contact S i, ∃ x ∈ T, x ∈ U j := by
    by_cases hi : i ∈ S
    · obtain ⟨T,hT,ht⟩ := h.reach i hi
      refine ⟨T,fun _ => ⟨hT,fun j hj => ?_⟩⟩
      obtain ⟨y,hy,hu⟩ := ht j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      exact ⟨y,hy,hu⟩
    exact ⟨∅, fun h => (hi h).elim⟩
  choose T hT using hr
  have ha : Anchored S R (G.contact S) w d B B := {
    X := X
    sites := U
    contact := T
    start := {x}
    roots := fun _ hi => ⟨x,mem_singleton_self _,(mem_filter.mp (mem_inter.mp hi).2).2⟩
    next := fun i hi => (hT i hi).2
    inside := fun _ _ => filter_subset _ _
    budget := h.bound
    capacity := fun i hi => (hT i hi).1
    initial := by simp }
  refine le_trans ?_ (anchored_price h.nonneg h.lower h.upper ha)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
    mul_nonneg (prod_nonneg fun i _ => h.nonneg i) (Real.exp_pos _).le)
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp he
  exact mem_filter.mpr ⟨ht,i,hi,mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp ht).1 hi,hx⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
