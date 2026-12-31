module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe

/-! The marked roots use arbitrary bounded raw tests. Child lists
refer only to deeper tasks, so their alarm and the second report
remain the original ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory
open Shield.Raw (Draw Evidence Weight Probe)

variable {T W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {V : T → Probe Λ W} {C : T → Finset (Finset T)} {θ : ℝ}
    {J : Set T} {F : T → Draw Λ W → ℝ} {δ : T → ℝ}
    {L : Frontier.Layout T} {i : T} {w v : Weight Λ W} {ε q : ℝ}
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ W) (Draw Λ W)]

def plan (V : T → Probe Λ W) (θ : ℝ) (C : T → Finset (Finset T)) (J : Set T)
    (F : T → Draw Λ W → ℝ) (δ : T → ℝ) : Survey T (Draw Λ W) where
  hit i := if i ∈ J then F i else (V i).hit θ
  first i := if i ∈ J then value ((V i).ref.posterior (V i).fixed) (F i) (δ i) else (V i).first
  second := (Raw.survey V θ C).second
  report := (Raw.survey V θ C).report
  choices := C

theorem hit (h : ∀ j ∈ J, Bounded (F j)) (i : T) :
    Bounded ((plan V θ C J F δ).hit i) := by
  change Bounded (if i ∈ J then F i else (V i).hit θ)
  split
  · next hi => exact h i hi
  exact (V i).bounded_hit θ

omit [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ W) (Draw Λ W)] in
theorem alarm_eq (h : ∀ S ∈ C i, ∀ j ∈ S, j ∉ J) :
    alarm (C i) (plan V θ C J F δ).hit = alarm (C i) (Raw.survey V θ C).hit := by
  have he (S) (hs : S ∈ C i) (j) (hj : j ∈ S) :
      (plan V θ C J F δ).hit j = (Raw.survey V θ C).hit j :=
    ite_eq_right (h S hs j hj)
  have ht : triggered (C i) (plan V θ C J F δ).hit = triggered (C i) (Raw.survey V θ C).hit := by
    ext x
    rw [mem_triggered,mem_triggered]
    exact exists_congr fun S => and_congr_right fun hs => forall_congr' fun j =>
      forall_congr' fun hj => by rw [he S hs j hj]
  unfold alarm
  rw [ht]

omit [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ W) (Draw Λ W)] in
theorem report (i : T) :
    (plan V θ C J F δ).report i ((plan V θ C J F δ).first i) := by
  intro x y h
  by_cases hi : i ∈ J
  · simp only [plan,ite_eq_left hi,value,(V i).ref.same _ h]
  simpa only [plan,ite_eq_right hi] using (V i).first_eq h

omit [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ W) (Draw Λ W)] in
theorem second (h : ∀ S ∈ C i, ∀ j ∈ S, j ∉ J) (x : Draw Λ W) :
    (plan V θ C J F δ).second i x =
      ∫ y, alarm (C i) (plan V θ C J F δ).hit y ∂(V i).ref.posterior (V i).fixed x := by
  rw [alarm_eq h]
  rfl

theorem good [IsProbabilityMeasure (V i).ref.law]
    (hw : (V i).ref.law = Frontier.reference L w.law v.law i) (hu : L.level i ≤ L.last)
    (h₀ : 0 ≤ δ i) (h₁ : δ i ≤ 1) (hε : δ i ≤ ε)
    (hf : i ∈ J → Bounded (F i) ∧ (∫ x, F i x ∂(V i).ref.law) ≤ ε)
    (hp : i ∉ J → (∫ x, (V i).first x ∂(V i).ref.law) ≤ ε) :
    Good (plan V θ C J F δ) L w.law v.law ε i ((plan V θ C J F δ).first i) := by
  refine ⟨hu,report i,?_,?_⟩
  · by_cases he : i ∈ J
    · simp only [plan,ite_eq_left he]
      exact bounded (hf he).1 h₀ h₁
    simp only [plan,ite_eq_right he]
    exact (V i).bounded_first
  rw [← hw]
  by_cases he : i ∈ J
  · simp only [plan,ite_eq_left he]
    exact small (hf he).1 ((V i).ref.stationary _) hε (hf he).2
  simp only [plan,ite_eq_right he]
  exact hp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
