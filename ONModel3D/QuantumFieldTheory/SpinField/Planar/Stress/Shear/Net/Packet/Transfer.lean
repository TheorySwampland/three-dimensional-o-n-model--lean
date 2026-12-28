module
public import UniqueCFT.Conformal.Kelvin.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Invert just one configuration in a product integral. Keeping the
two blocks separate avoids any assumption about distinctness of the
supports of windows within either block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (positions positions_twice differential)

variable {n : ℕ}

def Away (n : ℕ) : Set (Config 2 n) := {x | ∀ i, x i ≠ 0}

theorem measurable_away (n : ℕ) : MeasurableSet (Away n) := by
  rw [Away, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_apply i) continuous_const).measurableSet

theorem image_away (n : ℕ) : positions '' Away n = Away n := by
  have hm : Set.MapsTo positions (Away n) (Away n) :=
    fun _ hx i h => hx i (UniqueCFT.Kelvin.inv_eq_zero.mp h)
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr hm)
    (fun x hx => ⟨positions x,hm hx,positions_twice x⟩)

theorem ae_away (n : ℕ) : ∀ᵐ x : Config 2 n, x ∈ Away n :=
  ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure (Point 2))) i 0

theorem restrict_away (n : ℕ) : (volume : Measure (Config 2 n)).restrict (Away n) = volume :=
  Measure.restrict_eq_self_of_ae_mem (ae_away n)

/-- Pull back a density by the punctured configuration inversion. -/
def Pull (f g : Config 2 n → ℝ) : Prop :=
  ∀ᵐ x, g x = |(differential x).det| * f (positions x)

variable {f g : Config 2 n → ℝ}

theorem Pull.norm (h : Pull f g) : Pull (fun x => ‖f x‖) (fun x => ‖g x‖) := by
  filter_upwards [show ∀ᵐ x, g x = _ from h] with x hx
  rw [hx, norm_mul, Real.norm_of_nonneg (abs_nonneg _)]

theorem Pull.integral (h : Pull f g) : (∫ x, g x) = ∫ x, f x := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hi := (show Function.Involutive (@positions n) from positions_twice).injective
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_away n)
    (f' := differential) (fun _ hx => (UniqueCFT.Kelvin.hasFDerivAt_positions hx).hasFDerivWithinAt)
    hi.injOn f
  rw [image_away, restrict_away] at he
  exact (integral_congr_ae h).trans he.symm

theorem Pull.integrable (h : Pull f g) (hf : Integrable f) : Integrable g := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hi := (show Function.Involutive (@positions n) from positions_twice).injective
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurable_away n)
    (f' := differential) (fun _ hx => (UniqueCFT.Kelvin.hasFDerivAt_positions hx).hasFDerivWithinAt)
    hi.injOn f
  rw [image_away, IntegrableOn, IntegrableOn, restrict_away] at he
  exact (he.mp hf).congr (EventuallyEq.symm h)

theorem transfer {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    {f g : Config 2 n × Y → ℝ} (hf : Integrable f (volume.prod ν))
    (hg : AEStronglyMeasurable g (volume.prod ν))
    (h : ∀ᵐ y ∂ν, Pull (fun x => f (x,y)) (fun x => g (x,y))) :
    Integrable g (volume.prod ν) ∧ (∫ p, g p ∂volume.prod ν) = ∫ p, f p ∂volume.prod ν := by
  obtain ⟨hf₁,hf₂⟩ := (integrable_prod_iff' hf.aestronglyMeasurable).mp hf
  have hi : Integrable g (volume.prod ν) := by
    refine (integrable_prod_iff' hg).mpr ⟨?_, hf₂.congr ?_⟩
    · filter_upwards [h,hf₁] with y hy h₁ using hy.integrable h₁
    · filter_upwards [h] with y hy using hy.norm.integral.symm
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi, integral_prod_symm _ hf]
  exact integral_congr_ae (h.mono fun _ hy => hy.integral)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end
