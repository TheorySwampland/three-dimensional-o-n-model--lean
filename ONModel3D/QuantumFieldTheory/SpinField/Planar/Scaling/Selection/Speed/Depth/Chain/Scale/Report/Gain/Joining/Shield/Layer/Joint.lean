module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Table

/-! Identify the joint measure of the wall and the next reading.
This supplies the exact posterior experiment required by the
true-spin comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Carrier.Tier (coarse mix)
open Raw (Draw Evidence Weight Probe)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open LayerBridge.Exterior (read)
open Joining.Seed
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {F C E W : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℓ N t : ℕ} {S : Set Site} {i : ↥(box N)} {Λ T : Finset Site}
    {P : Recovery.Letter.Sensor F 0 ℓ} {K : F → Law C} {J : C → Law E}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : Weight Λ W} {u : Probe Λ W} {D : Evidence W}
local notation "Ω" => SpinConfiguration 2
open Carrier.Balance (Image)
open Frontier (Bounded)
variable {ν : ProbabilityMeasure Ω} {π : W → Word (F × C × E) N}

open Carrier (words)
open Stress.Fixed.Gap.Report (Test)
variable {p : Reference.Letters (F × C)}

namespace Table

variable (a : Table w ν π P K J) (h : Factors π u D ℓ S T i t)

omit [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSpace C] [MeasurableSpace E]
    [MeasurableSingletonClass F] [MeasurableSingletonClass C] [MeasurableSingletonClass E] in
theorem pair_eq (σ : Ω) (x : W) :
    (D.reading.view (read Λ σ,x),u.read.view (read Λ σ,x)) =
      (a.render h).pair σ (π x) := by
  let y := Function.surjInv a.onto (π x)
  have he : π y = π x := Function.surjInv_eq _ _
  have hd : D.same (read Λ σ,x) (read Λ σ,y) := by
    refine ⟨fun _ _ => rfl,h.fixed _ _ ?_⟩
    rw [he]
    exact fun _ => ⟨rfl,fun _ => rfl⟩
  exact Prod.ext (Evidence.view_eq.mpr hd)
    (h.reading _ _ (h.adds.same hd) (congrArg (fun z => (z i).1) he.symm))

variable [IsProbabilityMeasure w.law]

set_option maxHeartbeats 900000 in
theorem joint (hr : (mix P (Carrier.Tier.coarse P K) S).Records ν (words p N)) :
    w.law.map (fun z => (D.reading.view z,u.read.view z)) =
      ((a.render h).sample K J ν p P).map (fun x => ((a.render h).wall x.1,x.2)) := by
  let g := a.render h
  have : IsProbabilityMeasure (g.sample K J ν p P) := by unfold Render.sample; infer_instance
  have h₁ := (D.reading (Λ := Λ)).measurable.prodMk u.read.measurable
  have h₂ : Measurable (fun x : Data F C E N × Draw Λ W => (g.wall x.1,x.2)) :=
    (g.measurable.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun V hV => (measureReal_eq_measureReal_iff).mp ?_
  let f : Draw Λ W × Draw Λ W → ℝ := V.indicator 1
  have hf : Bounded f := ⟨measurable_one.indicator hV,fun x => by
    by_cases hx : x ∈ V <;> simp [f,hx],fun x => by
    by_cases hx : x ∈ V <;> simp [f,hx]⟩
  have ht : Stress.Fixed.Gap.Report.Test f 1 := ⟨hf.measurable,fun x => by
    rw [abs_of_nonneg (hf.lower x)]; exact hf.upper x⟩
  rw [← integral_indicator_one hV,← integral_indicator_one hV,
    integral_map h₁.aemeasurable hf.measurable.aestronglyMeasurable,
    integral_map h₂.aemeasurable hf.measurable.aestronglyMeasurable]
  refine (a.sample (f ∘ _) ⟨hf.measurable.comp h₁,fun _ => hf.lower _,fun _ => hf.upper _⟩).trans ?_
  refine Eq.trans ?_ (g.evaluate K J h.adds hr ht).symm
  exact integral_congr_ae (.of_forall fun σ =>
    (congrArg (a.law σ).mean (funext fun x => congrArg f (a.pair_eq h σ x))).trans
      ((a.readout σ).mean (fun y => f (g.pair σ y))))

def visit (hr : (mix P (Carrier.Tier.coarse P K) S).Records ν (words p N)) :
    Grade.Visit ν p P (Carrier.Tier.coarse P K) S i.val T t N w u D (Word (C × E) N) where
  extra := supplement (K := K) (J := J) (S := S) N
  fixed := stays (K := K) (J := J) (S := S)
  wall := (a.render h).wall
  measurable := (a.render h).measurable
  exterior := (a.render h).exterior
  channel := (a.render h).channel P K
  joint := a.joint h hr
  active := (a.render h).active h.adds
  local_read := (a.render h).local_eq P K h.adds

end Table

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
