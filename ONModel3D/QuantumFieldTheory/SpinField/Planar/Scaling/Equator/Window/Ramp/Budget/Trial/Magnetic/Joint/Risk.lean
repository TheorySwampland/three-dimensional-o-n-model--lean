module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Gate

/-! # Integrating the three excesses on the joint reference law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

variable (ν : Channel.State) (X : ℝ) {U J Q : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Channel.Field) (v : ℝ) (j : Tag)

theorem reading_blank (Q : Finset Site) (y : Output) :
    reading ν X U J ∅ ∅ (attach p y) Q = reading ν X U J ∅ ∅ (blank p) Q := by
  rw [reading,reading,state_blank ν X U J (attach p y)]
  rfl

theorem measurable_innovation (U J : Finset Site) (i : Fin 2) :
    Measurable fun y => innovation ν X U J D A y j i :=
  ((ratio_measurable ..).mul (measurable_prediction ..)).sub (measurable_prediction ..)

theorem measurable_attach : Measurable (attach p) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem wallExcess_lintegral :
    (∫⁻ y, ENNReal.ofReal (wallExcess ν X U J D A (attach p y) Q v) ∂referenceLaw) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (excess v (ratio ν X U (J ∪ Q) D A (fill Q (attach p y,x)) - 1)) ∂referenceLaw
        ∂reading ν X U J ∅ ∅ (blank p) Q := by
  let f := fun w : Output × Pattern 2 Q =>
    ENNReal.ofReal (excess v (ratio ν X U (J ∪ Q) D A (fill Q (attach p w.1,w.2)) - 1))
  have hf : Measurable f :=
    ((continuous_excess v).measurable.comp (((ratio_measurable ..).comp
      ((measurable_fill Q).comp (((measurable_attach p).comp measurable_fst).prodMk measurable_snd))).sub
      measurable_const)).ennreal_ofReal
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun y x => f (y,x)) hf.aemeasurable)
  apply lintegral_congr
  intro y
  rw [← reading_blank ν X p Q y]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_wallExcess ..)
    (ae_of_all _ fun _ => excess_nonneg ..)

theorem wallExcess_le {b : ℝ≥0∞}
    (h : ∀ x, (∫⁻ y, ENNReal.ofReal
      (excess v (ratio ν X U (J ∪ Q) D A (fill Q (attach p y,x)) - 1)) ∂referenceLaw) ≤ b) :
    (∫⁻ y, ENNReal.ofReal (wallExcess ν X U J D A (attach p y) Q v) ∂referenceLaw) ≤ b := by
  rw [wallExcess_lintegral ν X D A p v]
  exact (lintegral_mono h).trans (by simp)

theorem totalExcess_le {b c : ℝ≥0∞}
    (hw : ∀ x, (∫⁻ y, ENNReal.ofReal
      (excess v (ratio ν X U (J ∪ Q) D A (fill Q (attach p y,x)) - 1)) ∂referenceLaw) ≤ b)
    (hm : ∀ i, (∫⁻ y, ENNReal.ofReal
      (excess v (innovation ν X U J D A (attach p y) j i)) ∂referenceLaw) ≤ c) :
    (∫⁻ y, ENNReal.ofReal (totalExcess ν X U J D A (attach p y) Q v j) ∂referenceLaw) ≤ b + c + c := by
  have hi (i : Fin 2) : Measurable fun y => ENNReal.ofReal
      (excess v (innovation ν X U J D A (attach p y) j i)) :=
    ((continuous_excess v).measurable.comp
      ((measurable_innovation ..).comp (measurable_attach p))).ennreal_ofReal
  simp only [totalExcess,ENNReal.ofReal_add
    (add_nonneg (wallExcess_nonneg ..) (excess_nonneg ..)) (excess_nonneg ..),
    ENNReal.ofReal_add (wallExcess_nonneg ..) (excess_nonneg ..)]
  rw [lintegral_add_right _ (hi 1),lintegral_add_right _ (hi 0)]
  exact add_le_add (add_le_add (wallExcess_le ν X D A p v hw) (hm 0)) (hm 1)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
