module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Renew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the ordinary renewal below marked roots and the raw
expectation comparison at those roots. -/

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

variable {ex : Exterior (Draw Λ W)}
  [IsProbabilityMeasure w.law] [IsProbabilityMeasure v.law]

def Target (V : T → Probe Λ W) (θ : ℝ) (C : T → Finset (Finset T)) (J : Set T)
    (F : T → Draw Λ W → ℝ) (δ : T → ℝ) (i : T) : Prop :=
  let p := V i
  ∀ x, if i ∈ J then
    Cross (p.ref.posterior p.full x) (p.ref.posterior p.fixed x) (F i) (δ i) (C i)
      (Raw.survey V θ C).hit
  else
    Cross (p.ref.posterior p.full x) (p.ref.posterior p.fixed x) p.read.view (δ i) (C i)
      (Raw.survey V θ C).hit

theorem step
    (hj : ∀ j ∈ J, Bounded (F j)) (hJ : ∀ S ∈ C i, ∀ j ∈ S, j ∉ J)
    (hu : L.level i ≤ L.last) (hw : (V i).ref.law = Frontier.reference L w.law v.law i)
    (hθ : 0 < θ) (ht : θ ≤ 1) (hδ : 0 ≤ δ i) (hd : δ i ≤ θ/8) (hε : δ i ≤ ε)
    (hf : i ∈ J → (∫ x, F i x ∂(V i).ref.law) ≤ ε)
    (hp : i ∉ J → (∫ x, (V i).first x ∂(V i).ref.law) ≤ ε)
    (hb : Boundary (plan V θ C J F δ) L w.law i ex ((V i).ref.posterior (V i).wall))
    (hr : i ∈ J → Restores (plan V θ C J F δ) w.law i ex ((V i).ref.posterior (V i).wall))
    (hc : ∀ S ∈ C i, Children L i S) (hB : Frontier.Budget (C i) ε q (8/θ))
    (ha : Target V θ C J F δ i) :
    Frontier.Step (plan V θ C J F δ) L w.law v.law ε q (8/θ) i := by
  let X := plan V θ C J F δ
  let p := V i
  have : IsProbabilityMeasure (Frontier.reference L w.law v.law i) := by
    unfold Frontier.reference
    split <;> infer_instance
  have : IsProbabilityMeasure (V i).ref.law := by rw [hw]; infer_instance
  have h₁ := good (θ := θ) (C := C) hw hu hδ (by linarith) hε (fun h => ⟨hj i h,hf h⟩) hp
  have hx : ∀ j, Bounded (X.hit j) := hit hj
  have h₂ : Bounded (X.second i) := Raw.second_bounded V θ C (fun j => (V j).bounded_hit θ) i
  have h₃ : X.report i (X.second i) := Raw.second_report V θ C i
  have he : (∫ x, X.second i x ∂Frontier.reference L w.law v.law i) =
      ∫ x, alarm (C i) X.hit x ∂Frontier.reference L w.law v.law i := by
    rw [← hw]
    simp_rw [show ∀ x, X.second i x = ∫ y, alarm (C i) X.hit y ∂p.ref.posterior p.fixed x
      from second hJ]
    exact (bounded_alarm hx (C i)).invariant _ ((V i).ref.stationary _)
  by_cases hi : i ∈ J
  · refine ⟨hB,hc,h₁,h₃,h₂,he.trans_le (alarm_mean hx _),
      replacement hb (hr hi) hx h₁.bounded h₂ ?_ hB.nonneg hc⟩
    have he' : X.hit i = F i := ite_eq_left hi
    rw [he']
    refine prediction_le (P := p.ref.posterior p.fixed) (R := p.ref.posterior p.full)
      (δ := δ i) ?_ (hj i hi) hx (p.ref.tower (p.wall.left _)) (ite_eq_left hi)
      (second hJ) h₁.bounded h₂ ((le_div_iff₀ hθ).mpr (by linarith))
    intro x
    have h := ha x
    rw [ite_eq_left hi] at h
    unfold Cross
    change Compare _ _ _ (_ + (∫ y, alarm (C i) (plan V θ C J F δ).hit y ∂_) + ∫ y,
      alarm (C i) (plan V θ C J F δ).hit y ∂_)
    rw [alarm_eq hJ]
    exact h
  have hm := Raw.middle_probe V θ C i
  rw [hw] at hm
  have h₄ : Middle X (Frontier.reference L w.law v.law i) i p.read.view θ
      (p.ref.posterior p.wall) (p.ref.posterior p.fixed)
      (p.ref.posterior p.full) (p.ref.posterior p.known) := by
    refine ⟨hm.tower,hm.center,hm.stationary,second hJ,?_,?_⟩
    · rw [show X.first i = p.first from ite_eq_right hi]
      exact hm.first
    rw [show X.hit i = p.hit θ from ite_eq_right hi]
    exact hm.marked
  refine hb.step (h₄.detect hx h₁.bounded h₂ hd ?_) hθ hx h₁ h₂ h₃ he hB hc
  intro x
  have h := ha x
  rw [ite_eq_right hi] at h
  unfold Cross
  change Compare _ _ _ (_ + (∫ y, alarm (C i) (plan V θ C J F δ).hit y ∂_) + ∫ y,
    alarm (C i) (plan V θ C J F δ).hit y ∂_)
  rw [alarm_eq hJ]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
