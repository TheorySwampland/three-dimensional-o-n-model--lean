module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Seed

/-! A microscopic cylinder test includes the original private
draw and all later corrected laws. Its weighted reading uses
the original volume and its existing energy measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

def response (J : Word B m → Law U) (b : U → B) (g : Word B N → ℝ)
    (y : Site → Word B m) :=
  (Law.array fun z : ↥(box N) => J (y z.val)).mean (fun w => g (b ∘ w))

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem response_local (g : Word B N → ℝ) :
    DependsOn (response J b g) (↑(box N) : Set Site) := by
  intro y z h
  have he : (fun i : ↥(box N) => J (y i.val)) = fun i : ↥(box N) => J (z i.val) :=
    funext fun i => congrArg J (h i.val i.property)
  rw [response,response,he]

variable {ι : Type} (f : Joining.Experiment.Family ι B ν m) (t : Balance.Track B ρ J b G)

theorem response_eq (j : ι) (a : (f.volume t j).Readings)
    (h : box N ⊆ (f.layout j).leaf) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    sample (f.trial t j) 0 (box N) g =
      expect (Translation.Experiment.reports ((f.volume t j).seed a)) (response J b g) := by
  have he := first_row ((f.rows j).initial t (f.prices j) f.free h)
    (g := fun w => g (b ∘ w)) (fun _ => hg _)
  rw [Reflect.Readout.expect,Translation.Experiment.reports,ProbabilityMeasure.toMeasure_map,
    integral_map (Translation.Experiment.measurable _).aemeasurable
      (Carrier.Spin.word_measurable (response_local (J := J) (b := b) g)).aestronglyMeasurable]
  refine he.trans (Eq.trans ?_ ((f.volume t j).paid_display.law
    (fun w => response J b g ((f.volume t j).input w))).symm)
  exact sum_congr rfl fun w _ => congrArg ((f.trial t j).mass w * ·)
    (initial_eq (f.rows j) t (f.prices j) f.free h g w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
