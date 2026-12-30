module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Layer

/-! A large transition requires a large contrast on its prior or on the joint observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {Y Z A : Type} {D : Pair} {t : ℝ}

theorem view_read (D : Pair) (f : D.Ω → Y) : Realizes D (view D f) f id where
  maps _ hx := mem_image_of_mem id (mem_image_of_mem f hx)
  left g := (mass_sum D.atoms D.p f g).symm
  right g := (mass_sum D.atoms D.q f g).symm

private theorem filter_set {X : Type} {S T : Finset X} {E : X → Prop}
    [DecidablePred E] (h : ∀ x, x ∈ S ∧ E x ↔ x ∈ T) : S.filter E = T :=
  Finset.ext fun x => mem_filter.trans (h x)

theorem view_risk (D : Pair) (f : D.Ω → Y) (t : ℝ) :
    risk D (fun x => f x ∈ (view D f).bad t) = (view D f).mass t := by
  rw [(view_read D f).risk_eq (fun y => y ∈ (view D f).bad t)]
  unfold risk Pair.mass
  refine sum_congr ?_ (fun _ _ => rfl)
  refine @filter_set _ _ _ _ (fun _ => Classical.propDecidable _) ?_
  intro x
  exact ⟨And.right,fun hx => ⟨(mem_filter.mp hx).1,hx⟩⟩

theorem badge_risk (D : Pair) (t : ℝ) (f : D.Ω → Y) (a : D.Ω → A) (g : Y → Z) :
    risk D (fun x => 0 < badge D t f a g x) ≤
      (view D (joint (g ∘ f) a)).mass t + (view D (g ∘ f)).mass t := by
  rw [← view_risk,← view_risk]
  refine risk_union fun x _ hx => ?_
  by_contra! h
  change 0 < strike (joint (g ∘ f) a x ∉ (view D (joint (g ∘ f) a)).bad t ∧
    (g ∘ f) x ∉ (view D (g ∘ f)).bad t) at hx
  rw [strike,ite_eq_right (not_not.mpr h)] at hx
  exact (lt_irrefl _) hx

theorem badge_bound (D : Pair) (t : ℝ) (f : D.Ω → Y) (a : D.Ω → A) (g : Y → Z)
    (x : D.Ω) : badge D t f a g x ≤ 1 := by
  unfold badge failed strike
  split <;> simp

theorem badge_card {I : Type} (S : Finset I) (f : I → D.Ω → Y) (a : I → D.Ω → A)
    (g : I → Y → Z) (x : D.Ω) :
    (∑ i ∈ S, badge D t (f i) (a i) (g i) x) =
      (S.filter fun i => 0 < badge D t (f i) (a i) (g i) x).card := by
  refine Eq.trans ?_ (sum_boole (R := ℕ) (fun i => 0 < badge D t (f i) (a i) (g i) x) S)
  exact sum_congr rfl fun i _ => by
    have he := badge_bound D t (f i) (a i) (g i) x
    split <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
