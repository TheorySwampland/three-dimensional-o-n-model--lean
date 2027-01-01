module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Limit

/-! Read any injectively enumerated finite set of sites in the
actual infinite private array. The order of the names is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open MeasureTheory Finset Reference
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open Meet.Mixing.Private (observe array)
open scoped Classical

variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {Ω : Type} [MeasurableSpace Ω]
    (U : Sensor Ω A) (x : Ω)

theorem restricted (e : I → Site) (he : Function.Injective e) (g : (I → A) → ℝ) :
    (∫ y, g (y ∘ e) ∂U.given x) = (Law.array (fun i => U.read x (e i))).mean g := by
  have h (j : Site) : IsProbabilityMeasure (finiteLaw (U.read x j).mass) :=
    finiteLaw_probability (fun a => ((U.read x j).positive a).le) (U.read x j).total
  let F := fun y : Site → A => y ∘ e
  have hm : Measurable F := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have H : (U.given x).map F = finiteLaw (Law.array (fun i => U.read x (e i))).mass := by
    unfold Sensor.given F Function.comp
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun j => finiteLaw (U.read x j).mass)
      (f := e) he,Measure.infinitePi_eq_pi]
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.pi_singleton]
    simp only [finiteLaw,Measure.sum_apply_of_countable,smul_apply,smul_eq_mul,tsum_fintype]
    simp [Set.indicator]
    exact (ENNReal.ofReal_prod_of_nonneg
      (fun i _ => ((U.read x (e i)).positive (z i)).le)).symm
  rw [← integral_map hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable,H,
    integral_finiteLaw (fun z => ((Law.array (fun i => U.read x (e i))).positive z).le)]
  rfl

theorem finite_observe (S : Finset Site) (g : (↥S → A) → ℝ) :
    observe U S g x = ∫ y, g (fun i => y i.val) ∂U.given x :=
  (restricted U x (fun i : ↥S => i.val) Subtype.val_injective g).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
