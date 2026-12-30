module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Build

/-! Read the sites of one layer in a fixed order. Earlier sets depend only on this order, so every large transition is tested against a fixed local event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

variable {I Y Z A : Type} {D : Pair} {s : Scheme} {T : Finset I}
    {N k : ℕ} {c : ℝ}

def badge (D : Pair) (t : ℝ) (f : D.Ω → Y) (a : D.Ω → A) (g : Y → Z) (x : D.Ω) : ℕ :=
  failed D t (g ∘ f) a (g (f x),a x)

variable [Fintype A]

/-- The new state retains both the old state and the next symbol. -/
def CanRead (s : Scheme) (D : Pair) (f f' : D.Ω → Y) (a : D.Ω → A) (g : Y → Z) : Prop :=
  Fresh D.atoms f a ∧
  s.allowed (view D (joint (g ∘ f) a)) (view D (g ∘ f)) ∧
  cost D.atoms D.p f a g ≤ s.tolerance ∧ cost D.atoms D.q f a g ≤ s.tolerance ∧
  (∃ h : Y × A → Y, h ∘ joint f a = f') ∧ (∃ h : Y → Y × A, h ∘ f' = joint f a)

private theorem advance {f f' : D.Ω → Y} {a : D.Ω → A} {g : Y → Z} {v : Y → ℕ}
    (h : Builds s D f N k c v) (hp : Positive D) (hr : CanRead s D f f' a g) :
    ∃ v' : Y → ℕ, Builds s D f' (N+1) k c v' ∧
      ∀ x, v' (f' x) = v (f x) + badge D s.level f a g x := by
  obtain ⟨ha,hw,hl,hq,⟨u,hu⟩,⟨d,hd⟩⟩ := hr
  let F := fun z : Y × A => v z.1 + failed D s.level (g ∘ f) a (g z.1,z.2)
  refine ⟨F ∘ d,?_,fun x => congrArg F (congrFun hd x)⟩
  have he : Builds s D (u ∘ joint f a) (N+1) k c (F ∘ d) := by
    apply (h.read g hp ha hw hl hq).map u
    intro x _
    change F (joint f a x) ≤ F ((d ∘ (u ∘ joint f a)) x)
    rw [hu,hd]
  rwa [hu] at he

variable [DecidableEq I] (f : Finset I → D.Ω → Y) (a : I → D.Ω → A) (g : I → Y → Z)

/-- A deterministic order of the sites suffices. No letter of the history selects a site. -/
theorem traverse (hp : Positive D)
    (hstep : ∀ U ⊆ T, ∀ i ∈ T, i ∉ U → CanRead s D (f U) (f (insert i U)) (a i) (g i))
    (h : Builds s D (f ∅) N k c (fun _ => 0)) :
    ∃ (w : Y → ℕ) (J : I → Finset I), Builds s D (f T) (N+T.card) k c w ∧
      (∀ i ∈ T, J i ⊆ T ∧ i ∉ J i) ∧
      ∀ x, w (f T x) = ∑ i ∈ T, badge D s.level (f (J i)) (a i) (g i) x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => ∅,h,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨v,J,hv,hJ,he⟩ := ih fun U hU j hj =>
      hstep U (hU.trans (subset_insert ..)) j (mem_insert_of_mem hj)
    obtain ⟨w,hw,hw'⟩ := advance hv hp (hstep T (subset_insert ..) i (mem_insert_self ..) hi)
    rw [card_insert_of_notMem hi,← Nat.add_assoc]
    refine ⟨w,Function.update J i T,hw,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact ⟨subset_insert ..,hi⟩
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact ⟨(hJ j hj).1.trans (subset_insert ..),(hJ j hj).2⟩
    intro x
    rw [hw',he,sum_insert hi,Function.update_self,add_comm]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

theorem layer {k' : ℕ} {c' : ℝ} (hp : Positive D)
    (hstep : ∀ U ⊆ T, ∀ i ∈ T, i ∉ U → CanRead s D (f U) (f (insert i U)) (a i) (g i))
    (hc : ∀ J : I → Finset I, (∀ i ∈ T, J i ⊆ T ∧ i ∉ J i) →
      risk D (fun x => k' < ∑ i ∈ T, badge D s.level (f (J i)) (a i) (g i) x) ≤ c')
    (h : Builds s D (f ∅) N k c (fun _ => 0)) :
    Builds s D (f T) (N+T.card) (k+k') (c+c') (fun _ => 0) := by
  obtain ⟨w,J,hw,hJ,he⟩ := traverse f a g hp hstep h
  exact hw.settle ((risk_mono fun x _ hv => hv.trans_eq (he x)).trans (hc J hJ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
