module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Marginal
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Mixture of the posterior laws after adding a true record

The report is allowed to include angles already known. Removing
that overlap gives a density with respect to a product sphere law
and leaves the composed posterior unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory

variable (ν : Channel.State) (X : ℝ) {U J : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) {P : Finset Site}

theorem mixture_new (hP : P ⊆ U \ J) :
    update ν X U J D A p P ∘ₘ reading ν X U J D A p P =
      (state ν X U J D A p).toMeasure := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Kernel.const_apply,integral_reading_density ν X D A p hP]
  exact (integral_split ν X D A p hP F.continuous).symm

theorem fill_erase (P : Finset Site) (η : Pattern 2 (U \ J)) :
    fill P (p,read P (fillRegion (U \ J) p.1.1 η)) =
      fill (P \ J) (p,read (P \ J) (fillRegion (U \ J) p.1.1 η)) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  by_cases hi : i ∈ P <;> by_cases hj : i ∈ J <;>
    simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,hi,hj]

theorem mixture_erase (U J P : Finset Site) :
    update ν X U J D A p P ∘ₘ reading ν X U J D A p P =
      update ν X U J D A p (P \ J) ∘ₘ reading ν X U J D A p (P \ J) := by
  ext s hs
  have h (T : Finset Site) :
      (update ν X U J D A p T ∘ₘ reading ν X U J D A p T) s =
        ∫⁻ η, ENNReal.ofReal (posterior ν X U J D A p η) *
          update ν X U J D A p T (read T (fillRegion (U \ J) p.1.1 η)) s
            ∂reference 2 (U \ J) := by
    let κ := update ν X U J D A p T
    have hk := κ.measurable_coe hs
    rw [Measure.bind_apply hs κ.aemeasurable,reading,
      lintegral_map hk (continuous_read T).measurable]
    exact lintegral_state ν X U J D A p (hk.comp (continuous_read T).measurable)
  rw [h,h]
  have he : J ∪ (P \ J) = J ∪ P := union_sdiff_self_eq_union
  refine lintegral_congr fun η => ?_
  simp only [update_apply,he,fill_erase p P η]

theorem mixture (hP : P ⊆ U) :
    update ν X U J D A p P ∘ₘ reading ν X U J D A p P =
      (state ν X U J D A p).toMeasure :=
  (mixture_erase ν X D A p U J P).trans
    (mixture_new ν X D A p (sdiff_subset_sdiff hP (Subset.refl _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
