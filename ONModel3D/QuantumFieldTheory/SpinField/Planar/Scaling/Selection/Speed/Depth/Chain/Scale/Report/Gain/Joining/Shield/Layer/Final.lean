module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Ground

/-! The joint key of the terminal probe is a projection of the
actual repeated-sensor experiment. No change of the underlying
reference law is needed to invoke its uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Raw (Draw Evidence Weight Probe)
open Frontier (Bounded)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index)
open Recovery.Letter (Word)
open LayerBridge.Exterior (read)
open UniqueCFT.Report (Law)
open Carrier (Reported words)
open Reflect.Trial (key samples)
open scoped Classical ENNReal ProbabilityTheory

variable {B W Y : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : Reference.Letters B}
    {ℓ N t : ℕ} {P : Recovery.Letter.Sensor B 0 ℓ}
    {Λ H R S T : Finset Site} {w : Weight Λ W} {f : W → Y} {i : Site}
    {κ δ θ : ℝ}
local notation "Ω" => SpinConfiguration 2

open Joining.Seed
open Stress.Fixed.Gap.Report (Test)
open Real (exp)

namespace Ground

variable [IsProbabilityMeasure w.law] (a : Ground w ν P N H R S T i t f)

def view := (((terminal w f H R S).wall.join (angles W S)).reading (Λ := Λ)).view

set_option maxHeartbeats 700000 in
omit [Nonempty B] in
theorem joint (hp : Reported ν p P κ δ) :
    (samples ν p P N).map ((view (w := w) (f := f) (H := H) (R := R) (S := S)) ∘ a.lift) =
      w.law.map (view (w := w) (f := f) (H := H) (R := R) (S := S)) := by
  let D := (terminal w f H R S).wall.join (angles W S)
  let r := (D.reading (Λ := Λ)).view
  have hm : Measurable r := D.reading.measurable
  refine Measure.ext fun V hV => (measureReal_eq_measureReal_iff).mp ?_
  let g : Draw Λ W → ℝ := V.indicator 1
  have hg : Bounded g := ⟨measurable_one.indicator hV,fun x => by
    by_cases hx : x ∈ V <;> simp [g,hx],fun x => by
    by_cases hx : x ∈ V <;> simp [g,hx]⟩
  let b (z : Pattern 2 Λ × Word B N) := g (r (z.1,Function.surjInv a.onto z.2))
  have hb : Bounded b :=
    ⟨hg.measurable.comp (hm.comp
      (measurable_fst.prodMk ((measurable_of_finite (Function.surjInv a.onto)).comp measurable_snd))),
      fun _ => hg.lower _,fun _ => hg.upper _⟩
  have ht : Stress.Fixed.Gap.Report.Test (g ∘ r ∘ a.lift) 1 :=
    ⟨hg.measurable.comp (hm.comp a.measurable),fun x =>
      (abs_of_nonneg (hg.lower _)).trans_le (hg.upper _)⟩
  rw [← integral_indicator_one hV,← integral_indicator_one hV]
  change (∫ x, g x ∂(samples ν p P N).map (r ∘ a.lift)) = ∫ x, g x ∂w.law.map r
  rw [
    integral_map (hm.comp a.measurable).aemeasurable hg.measurable.aestronglyMeasurable,
    integral_map hm.aemeasurable hg.measurable.aestronglyMeasurable]
  refine (hp.records N |>.average ht).trans ?_
  refine Eq.trans ?_ ((a.sample b hb).symm.trans ?_)
  · exact integral_congr_ae (.of_forall fun σ => P.integral_draw σ (fun y => b (read Λ σ,y)))
  refine integral_congr_ae (.of_forall fun x => congrArg g (Evidence.view_eq.mpr ?_))
  exact ⟨fun _ _ => rfl,⟨a.local_eq _ _ (Function.surjInv_eq a.onto _).symm,rfl⟩,rfl⟩

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ C c : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ {B W Y : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
      [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
      {Λ H R S : Finset Site} {w : Weight Λ W} [IsProbabilityMeasure w.law] {f : W → Y}
      {ℓ N t : ℕ} {P : Recovery.Letter.Sensor B 0 ℓ} {p : Reference.Letters B} {κ δ θ : ℝ}
      {i : Site} {T : Finset Site},
      Ground w ν P N H R S T i t f →
      Reported ν p P κ δ → δ ≤ δ₀ → 16 ≤ t → StatisticalMechanics.move i (box t) ⊆ box N →
      i ∈ T → T ⊆ box N → 0 < θ →
      (∫ y, (terminal w f H R S).hit θ y ∂w.law) ≤ 8/θ * (C*(1+(t:ℝ))^2*exp (-(c*t))) := by
  obtain ⟨δ₀,C,c,hδ,hC,hc,hh⟩ := Hit.uniform hν
  refine ⟨δ₀,C,c,hδ,hC,hc,?_⟩
  intro B W Y _ _ _ _ _ _ _ Λ H R S w _ f ℓ N t P p κ δ θ i T a hp hd ht hn hi hT hθ
  exact hh hp hd ht hn hi hT hθ a.measurable (a.joint hp) a.recover a.exterior a.reveal

end Ground

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
