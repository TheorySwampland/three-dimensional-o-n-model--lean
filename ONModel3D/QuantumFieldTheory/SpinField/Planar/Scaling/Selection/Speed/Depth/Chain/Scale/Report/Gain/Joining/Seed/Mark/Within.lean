module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Inside

/-! The marked average reads the same fixed information. No
new child alarm enters the conditional restoration. -/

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

omit [∀ i, Nonempty (A i)]
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ (∀ i, A i)) (Draw Λ (∀ i, A i))] in
theorem unit_eq (hi : Within (Λ := Λ) (V i).fixed S R)
    (hj : ∀ A ∈ C i, ∀ j ∈ A, Within (Λ := Λ) (V j).wall S R)
    (hJ : ∀ A ∈ C i, ∀ j ∈ A, j ∉ J)
    (u v : Draw Λ (∀ i, A i)) :
    unit (plan V θ C J F δ) i (splice S R u v) = unit (plan V θ C J F δ) i v := by
  have he := three_eq (θ := θ) hi hj u v
  have ha := (report (V := V) (θ := θ) (C := C) (J := J) (F := F) (δ := δ) i v _
    (hi u v)).symm
  have hb := congrArg (fun x => x.2.1) he
  have hc := congrArg (fun x => x.2.2) he
  unfold unit Frontier.inside
  rw [ha,show (plan V θ C J F δ).choices i = C i from rfl,alarm_eq hJ]
  exact congrArg (· / 3) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hb) hc)

omit [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ (∀ i, A i)) (Draw Λ (∀ i, A i))] in
theorem local_transfer [IsProbabilityMeasure w.law] (h : Box (V i) S R K)
    (hν : IsFreeBoundaryState betaChi ν) (hw : Carries w ν K f) (hv : Carries (V i).ref ν K g)
    (hf : ∀ u v, (V i).wall.same u v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    {a b : Draw Λ (∀ i, A i) → ℝ} (ha : Bounded a)
    (he : ∀ u v, a (splice S R u v) = a v) (hb : Bounded b)
    (hm : Measurable[(((beyond (Λ := Λ) S R).join (V i).wall).outside Λ).info] b) :
    (∫ x, (∫ y, a y ∂(V i).ref.posterior (V i).wall x)*b x ∂w.law) =
      ∫ x, a x*b x ∂w.law := by
  refine Raw.transfer ha hb hm fun x => ?_
  exact (h.trade (clear S R) hν hw hv hf (fun u v _ => he u v) x).equal ha fun _ _ he => he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
