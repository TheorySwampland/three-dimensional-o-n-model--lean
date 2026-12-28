module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Gate

/-! # Integrating the wall and trial tests under fair signs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) {U J Q : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : White.Sample) (v : ℝ) (j : Tag)

theorem reading_empty_eq (hq : Q ⊆ U \ J) (y z : Tag → Relay.Bit) :
    reading ν X U J D ∅ (p,y) Q = reading ν X U J D ∅ (p,z) Q := by
  simp only [reading_eq ν X D ∅ _ hq,nextDensity,density_empty,fill]

theorem wallExcess_lintegral (hq : Q ⊆ U \ J) (z : Tag → Relay.Bit) :
    (∫⁻ y, ENNReal.ofReal (wallExcess ν X U J D A (p,y) Q v) ∂bits) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,y),x)) - 1)) ∂bits
        ∂reading ν X U J D ∅ (p,z) Q := by
  let f := fun w : (Tag → Relay.Bit) × Pattern 2 Q =>
    ENNReal.ofReal (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,w.1),w.2)) - 1))
  have hf : Measurable f :=
    ((continuous_excess v).measurable.comp (((measurable_evidence ..).comp
      ((measurable_fill Q).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).sub
      measurable_const)).ennreal_ofReal
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun y x => f (y,x)) hf.aemeasurable)
  apply lintegral_congr
  intro y
  rw [← reading_empty_eq ν X D p hq y z]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_wallExcess ..)
    (ae_of_all _ fun _ => excess_nonneg ..)

theorem wallExcess_le (hq : Q ⊆ U \ J) {b : ℝ≥0∞}
    (h : ∀ x, (∫⁻ y, ENNReal.ofReal
      (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,y),x)) - 1)) ∂bits) ≤ b) :
    (∫⁻ y, ENNReal.ofReal (wallExcess ν X U J D A (p,y) Q v) ∂bits) ≤ b := by
  rw [wallExcess_lintegral ν X D A p v hq (fun _ _ => false)]
  exact (lintegral_mono h).trans (by simp)

theorem totalExcess_le (hq : Q ⊆ U \ J) {b c : ℝ≥0∞}
    (hw : ∀ x, (∫⁻ y, ENNReal.ofReal
      (excess v (evidence ν X U (J ∪ Q) D A (fill Q ((p,y),x)) - 1)) ∂bits) ≤ b)
    (hm : ∀ i, (∫⁻ y, ENNReal.ofReal
      (excess v (innovation ν X U J D A (p,y) j i)) ∂bits) ≤ c) :
    (∫⁻ y, ENNReal.ofReal (totalExcess ν X U J D A (p,y) Q v j) ∂bits) ≤ b + c + c := by
  have hi (i : Fin 2) : Measurable fun y => ENNReal.ofReal
      (excess v (innovation ν X U J D A (p,y) j i)) :=
    ((continuous_excess v).measurable.comp
      ((measurable_innovation ..).comp measurable_prodMk_left)).ennreal_ofReal
  simp only [totalExcess,ENNReal.ofReal_add
    (add_nonneg (wallExcess_nonneg ..) (excess_nonneg ..)) (excess_nonneg ..),
    ENNReal.ofReal_add (wallExcess_nonneg ..) (excess_nonneg ..)]
  rw [lintegral_add_right _ (hi 1),lintegral_add_right _ (hi 0)]
  exact add_le_add (add_le_add (wallExcess_le ν X D A p v hq hw) (hm 0)) (hm 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
