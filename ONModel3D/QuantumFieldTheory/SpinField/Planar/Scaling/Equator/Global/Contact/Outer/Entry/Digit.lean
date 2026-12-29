module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Digit
import Mathlib.Tactic.Linarith

/-! A sufficiently accurate score controls the whole remote alphabet.
Only the error from reading the base with digits needs to be added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory Filter UniqueCFT.Entropy
open Plane.Bridge (Config)
open Recovery.Relay.Label (decode centered digit_left_tv)
open Reveal (seen)

variable {ν : ProbabilityMeasure Config} {K : Type} [Fintype K] {b : Config → K}
    {η : ℝ} {N : ℕ}

theorem Estimate.digit {D Z Y : MeasurableSpace Config}
    {X V I : Type} [Fintype X] [Fintype V] [Fintype I] [DecidableEq I]
    [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace I]
    [MeasurableSingletonClass X] [MeasurableSingletonClass V] [MeasurableSingletonClass I]
    (h : Estimate ν D Z Y b η) {r : Config → X} {g : Config → V}
    (hr : Measurable[MeasurableSpace.pi] r) (hg : Measurable[MeasurableSpace.pi] g)
    (hD : Measurable[D] r) (hY : Measurable[Y] g)
    (f : X → K → Fin (N+1)) (a : X → I)
    (hs : letI : MeasurableSpace Config := MeasurableSpace.pi
          (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure D b k x -
            decode N (f (r x) k)| ∂ν.toMeasure) ≤ η + η)
    (ht : letI : MeasurableSpace Config := MeasurableSpace.pi
          ∀ F : V → X → ℝ, (∀ i x, 0 ≤ F i x ∧ F i x ≤ 1) →
          |(∫ x, centered ν.toMeasure (MeasurableSpace.comap (a ∘ r) inferInstance)
              (F (g x) ∘ r) x ∂ν.toMeasure) -
            ∫ x, centered ν.toMeasure (MeasurableSpace.comap (f ∘ r) inferInstance ⊔ Z)
              (F (g x) ∘ r) x ∂ν.toMeasure| ≤ η) :
    left (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi ν) r g a ≤ 12*η := by
  let _ : MeasurableSpace Config := MeasurableSpace.pi
  refine (digit_left_tv (μ := ν.toMeasure) hr hg a (d := 6*η) ?_).trans (by linarith)
  intro F hF
  have h₁ := h N (f ∘ r) ((measurable_of_countable f).comp hD) hs
    (F := fun i => F i ∘ r) hY (fun i => (measurable_of_countable _).comp hD)
      (fun i x => hF i (r x))
  have h₂ := ht F hF
  have triangle (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (triangle _ _).trans ((add_le_add h₂ h₁).trans (by linarith))

variable [DecidableEq K] {A B P Q : Finset Sweep.Site} {a : Config → K → Fin (N+1)} {d : ℝ}

theorem bank_of_estimate (he : 0 < η) (hd : 12*η ≤ d)
    (h : Estimate ν (seen ↑(P \ A)) ⊥ (seen ↑(Q \ B)) b η) (ha : Measurable a)
    (hs : (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen ↑(P \ A)) b k x -
      decode N (a x k)| ∂ν.toMeasure) ≤ η) :
    bank ν A B P Q a d := by
  intro f hf
  filter_upwards [eventually_score (f := fun m => f m ∘ rim A P m) b ha hf he hs] with m hm
  refine (h.digit (measurable_rim A P m) (measurable_rim B Q m) (measurable_rim_seen _ _ _)
    (measurable_rim_seen _ _ _) (f m) (f m) hm ?_).trans hd
  intro F _
  simp only [sup_bot_eq,sub_self,abs_zero]
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
