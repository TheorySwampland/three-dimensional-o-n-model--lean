module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Measure.Prod
import UniqueCFT.Entropy.Kosaki.ProductTotal

/-! Integrals over measurable rectangles determine an integrable
complex function. This also applies after a measurable coding with
a measurable left inverse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem rectangle_zero {μ : Measure (X × Y)} [IsFiniteMeasure μ] {f : X × Y → ℂ}
    (hf : Integrable f μ)
    (h : ∀ s : Set X, MeasurableSet s → ∀ t : Set Y, MeasurableSet t →
      (∫ z in s ×ˢ t, f z ∂μ) = 0) : f =ᵐ[μ] 0 := by
  have real_part {u : X × Y → ℝ} (hu : Integrable u μ)
      (hr : ∀ s : Set X, MeasurableSet s → ∀ t : Set Y, MeasurableSet t →
        (∫ z in s ×ˢ t, u z ∂μ) = 0) :
      ∀ s : Set (X × Y), MeasurableSet s → (∫ z in s, u z ∂μ) = 0 := by
    refine UniqueCFT.Entropy.Kosaki.setIntegral_zero_of_pi hu le_rfl
      generateFrom_prod isPiSystem_prod
      ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩ ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hr s hs t ht
  have hre := real_part hf.re fun s hs t ht => by
    rw [integral_re hf.integrableOn, h s hs t ht]
    simp
  have him := real_part hf.im fun s hs t ht => by
    rw [integral_im hf.integrableOn, h s hs t ht]
    simp
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => Complex.ext ?_ ?_
  · have hr := hre s hs
    rw [integral_re (μ := μ.restrict s) hf.integrableOn] at hr
    exact hr
  · have hi := him s hs
    rw [integral_im (μ := μ.restrict s) hf.integrableOn] at hi
    exact hi

theorem rectangle_zero_of_map {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℂ} (hf : Integrable f μ) (e : Z → X × Y) (g : X × Y → Z)
    (he : Measurable e) (hg : Measurable g) (hge : Function.LeftInverse g e)
    (h : ∀ s : Set X, MeasurableSet s → ∀ t : Set Y, MeasurableSet t →
      (∫ z in e ⁻¹' (s ×ˢ t), f z ∂μ) = 0) : f =ᵐ[μ] 0 := by
  have hmap : (μ.map e).map g = μ := by
    rw [Measure.map_map hg he, show g ∘ e = id from funext hge, Measure.map_id]
  have hfg : Integrable (f ∘ g) (μ.map e) := by
    apply Integrable.comp_measurable _ hg
    rwa [hmap]
  have hz := rectangle_zero hfg fun s hs t ht => by
    rw [setIntegral_map (hs.prod ht) hfg.aestronglyMeasurable he.aemeasurable]
    rw [show (fun x => (f ∘ g) (e x)) = f from funext fun x => congrArg f (hge x)]
    exact h s hs t ht
  refine (ae_of_ae_map he.aemeasurable hz).mono fun x hx => ?_
  change f (g (e x)) = 0 at hx
  change f x = 0
  simpa only [hge x] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
