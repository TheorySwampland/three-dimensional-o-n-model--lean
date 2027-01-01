module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Within

/-! Both the normalized sum and the inserted event can be
restored through the raw wall, with all distant terms fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory

open NonGaussian
open Shield.Raw (Draw Evidence Weight Probe)
open Shield.Raw.Exchange
open scoped ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {w : Weight Λ (∀ i, A i)} {f g : Draw Λ (∀ i, A i) → ℝ≥0∞}
    {T : Type} {V : T → Probe Λ (∀ i, A i)} {C : T → Finset (Finset T)} {θ : ℝ}
    {J : Set T} {F : T → Draw Λ (∀ i, A i) → ℝ} {δ : T → ℝ}
    {L : Frontier.Layout T} {i : T} {ε q : ℝ}
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ (∀ i, A i)) (Draw Λ (∀ i, A i))]

theorem boundary [IsProbabilityMeasure w.law] (h : Box (V i) S R K)
    (hν : IsFreeBoundaryState betaChi ν) (hw : Carries w ν K f) (hv : Carries (V i).ref ν K g)
    (hf : ∀ u v, (V i).wall.same u v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    (hi : Within (Λ := Λ) (V i).fixed S R)
    (hj : ∀ A ∈ C i, ∀ j ∈ A, Within (Λ := Λ) (V j).wall S R)
    (hJ : ∀ A ∈ C i, ∀ j ∈ A, j ∉ J)
    (ho : ∀ j, L.apart i j → (V j).wall.Adds (beyond (Λ := Λ) S R))
    (hu : ∀ j, L.apart i j → (V j).fixed.Adds (beyond (Λ := Λ) S R))
    (hl : i ∈ J → ∀ u v, F i (splice S R u v) = F i v)
    (hs : ∀ j ∈ J, L.apart i j → ∀ x y, (beyond (Λ := Λ) S R).same x y → F j x = F j y)
    (hb : ∀ j ∈ J, Bounded (F j)) (h₀ : 0 ≤ δ i) (h₁ : δ i ≤ 1) :
    let X := plan V θ C J F δ
    let ex := ((beyond (Λ := Λ) S R).join (V i).wall).outside Λ
    let P := (V i).ref.posterior (V i).wall
    Boundary X L w.law i ex P ∧ (i ∈ J → Restores X w.law i ex P) := by
  let X := plan V θ C J F δ
  let D := beyond (A := A) (Λ := Λ) S R
  have hg : ∀ j, Bounded (X.hit j) := hit hb
  have ha : Bounded (X.first i) := by
    by_cases he : i ∈ J
    · simp only [X,plan,ite_eq_left he]
      exact bounded (hb i he) h₀ h₁
    simp only [X,plan,ite_eq_right he]
    exact (V i).bounded_first
  have hc : Bounded (X.second i) := Raw.second_bounded V θ C (fun j => (V j).bounded_hit θ) i
  have hz := normalized hg ha hc
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    refine Evidence.uses.mpr fun x y hxy => ?_
    have he := (D.left (V i).wall).same hxy
    by_cases h' : j ∈ J
    · simp only [plan,ite_eq_left h']
      exact hs j h' hj _ _ he
    simp only [plan,ite_eq_right h']
    exact (V j).hit_eq θ ((ho j hj).same he)
  · intro j hj a h'
    exact Evidence.uses.mpr fun x y hxy => h' x y
      ((hu j hj).same ((D.left (V i).wall).same hxy))
  · intro b h' hm
    exact scaled hz h' (local_transfer h hν hw hv hf hz (unit_eq hi hj hJ) h' hm)
  intro he b h' hm
  refine local_transfer h hν hw hv hf (hg i) ?_ h' hm
  rw [show X.hit i = F i from ite_eq_left he]
  exact hl he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
