module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Arrival

/-! All unweighted entries at the input cut are integrals of the product
of the bottom sensor masses over the original spin state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

open LayerBridge.Exterior (read)
open UniqueCFT.Observation
open Translation (event event_mean)
local instance (priority := 2000) indexDecidableInput (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

namespace Rows

variable {r v : Rows L B} (t : Balance.Track B ρ J b G)
    (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)


theorem unweighted_entries {S : Finset Site} (hS : S ⊆ L.leaf)
    (y : ↥S → Word B m) :
    entries (r.volume t p hν).unweighted S y =
      ∫ σ, ∏ z : ↥S, (r.start ρ.kernel (read L.region σ) z.val).mass (y z) ∂ν.toMeasure := by
  let a := r.volume t p hν
  let F := event S y
  have hF : Stress.Fixed.Gap.Report.Test F 1 := by
    refine ⟨measurable_const.indicator ((measurable_restrict S) (measurableSet_singleton _)),?_⟩
    intro x
    by_cases h : S.restrict x = y <;> simp [F,event,cylinder,h]
  have hm : Measurable (fun x : SpinConfiguration 2 × a.State => a.input x.2) :=
    (measurable_of_finite a.input).comp measurable_snd
  rw [← event_mean]
  change (∫ w, F w ∂a.priorLaw.map (fun x => a.input x.2)) = _
  rw [integral_map hm.aemeasurable hF.1.aestronglyMeasurable]
  have hk (w : a.State) : Measurable (fun σ =>
      (a.book.law (read a.region σ)).mass w) :=
    (Joining.Shield.Raw.measurable_law a.rows w).comp (LayerBridge.Exterior.continuous_read _).measurable
  refine (Seed.Sample.mean ν (K := a.book.law ∘ read a.region) hk (hF.comp hm)).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let g (x : ↥S → Word B m) := if x = y then (1:ℝ) else 0
  have hx (w : L.State B U) : F (L.input w) = g (S.restrict (L.input w)) := by
    simp [F,event,cylinder,Set.indicator,g]
  change ((r.book t).law (read L.region σ)).mean (fun w => F (L.input w)) = _
  simp_rw [hx]
  have hi := r.independent_input t (read L.region σ) (z := fun z : ↥S => z.val)
    Subtype.val_injective (fun z => hS z.property)
  refine (hi.image.mean g).trans ?_
  simp only [g,Law.mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
