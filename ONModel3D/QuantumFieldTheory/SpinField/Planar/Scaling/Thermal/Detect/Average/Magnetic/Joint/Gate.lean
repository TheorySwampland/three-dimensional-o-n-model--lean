module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
import Mathlib.Tactic.Linarith

/-! Excess bounds for the likelihood and both clipped coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (Q : Finset Site) (v : ℝ)

variable (β) in
/-- Mean excess of the likelihood with the additional wall pinned. -/
def wallExcess : ℝ :=
  ∫ x, excess v (ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - 1)
    ∂reading β ν X U J ∅ ∅ p Q

theorem wallExcess_nonneg : 0 ≤ wallExcess β ν X U J D A p Q v :=
  integral_nonneg fun _ => excess_nonneg _ _

theorem integrable_wallExcess :
    Integrable (fun x => excess v (ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - 1))
      (reading β ν X U J ∅ ∅ p Q) :=
  ((continuous_excess v).comp
    ((continuous_ratio_next ν X U J D A p Q).sub continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem wallExcess_lower :
    8 * deviation β ν X U J D A p Q / v ≤ 1 + wallExcess β ν X U J D A p Q v := by
  let t := fun x => ratio β ν X U (J ∪ Q) D A (fill Q (p,x)) - 1
  let μ := reading β ν X U J ∅ ∅ p Q
  have hc : Continuous t := (continuous_ratio_next ..).sub continuous_const
  have hi : Integrable (fun x => 8 * |t x| / v) μ :=
    ((continuous_const.mul hc.abs).div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : Integrable (fun x => excess v (t x)) μ := integrable_wallExcess ..
  have ht : (∫ x, 8 * |t x| / v ∂μ) ≤ ∫ x, (1 + excess v (t x)) ∂μ :=
    integral_mono hi ((integrable_const 1).add hi') fun x => excess_lower v (t x)
  rw [integral_div,integral_const_mul,integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul] at ht
  exact ht

variable (j : Tag)

variable (β) in
/-- One wall test and both signal coordinates. -/
def totalExcess : ℝ :=
  wallExcess β ν X U J D A p Q v + excess v (innovation β ν X U J D A p j 0) +
    excess v (innovation β ν X U J D A p j 1)

variable {v}

theorem bad_one_le (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1) (hp : p ∈ bad β ν X U J D A j Q v) :
    1 ≤ totalExcess β ν X U J D A p Q v j := by
  by_contra! h
  refine not_bad ν X D A p j hq hv' ?_ hp
  have he := wallExcess_lower (β := β) ν X U J D A p Q v
  have hw := wallExcess_nonneg (β := β) ν X U J D A p Q v
  have h₀ := excess_nonneg v (innovation β ν X U J D A p j 0)
  have h₁ := excess_nonneg v (innovation β ν X U J D A p j 1)
  unfold totalExcess at h
  constructor
  · have ht : 8 * deviation β ν X U J D A p Q / v ≤ 2 := by linarith
    linarith [(div_le_iff₀ hv).mp ht]
  intro i
  have ht := excess_lower v (innovation β ν X U J D A p j i)
  have hi : 8 * |innovation β ν X U J D A p j i| / v ≤ 2 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> linarith
  linarith [(div_le_iff₀ hv).mp hi]

variable {U J Q}

theorem ratio_le_excess (hq : Q ⊆ U \ J) (hv : 0 < v) (hv' : v ≤ 1)
    (hp : p ∈ bad β ν X U J D A j Q v) :
    ratio β ν X U J D A p ≤ 2 * totalExcess β ν X U J D A p Q v j := by
  have h₁ := bad_one_le ν X U J D A p Q j hq hv hv' hp
  have h₂ := (div_le_iff₀ hv).mp (wallExcess_lower (β := β) ν X U J D A p Q v)
  have h₃ := (abs_le.mp (ratio_sub_one_le (β := β) ν X D A p hq)).2
  have h₄ := h₂.trans (mul_le_of_le_one_right
    (add_nonneg zero_le_one (wallExcess_nonneg ..)) hv')
  have h₅ : wallExcess β ν X U J D A p Q v ≤ totalExcess β ν X U J D A p Q v j :=
    le_trans (le_add_of_nonneg_right (excess_nonneg ..)) (le_add_of_nonneg_right (excess_nonneg ..))
  linarith

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

variable (ν : Channel.State) (X : ℝ) {U J Q : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Channel.Field) (v : ℝ) (j : Tag)

theorem reading_blank (Q : Finset Site) (y : Output) :
    reading β ν X U J ∅ ∅ (Joint.attach p y) Q = reading β ν X U J ∅ ∅ (blank p) Q := by
  rw [reading,reading,state_blank ν X U J (Joint.attach p y)]
  rfl

theorem measurable_innovation (U J : Finset Site) (i : Fin 2) :
    Measurable fun y => innovation β ν X U J D A y j i :=
  ((ratio_measurable ..).mul (measurable_prediction ..)).sub (measurable_prediction ..)

theorem wallExcess_lintegral :
    (∫⁻ y, ENNReal.ofReal (wallExcess β ν X U J D A (Joint.attach p y) Q v) ∂referenceLaw) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (excess v (ratio β ν X U (J ∪ Q) D A (fill Q (Joint.attach p y,x)) - 1)) ∂referenceLaw
        ∂reading β ν X U J ∅ ∅ (blank p) Q := by
  let f := fun w : Output × Pattern 2 Q =>
    ENNReal.ofReal (excess v (ratio β ν X U (J ∪ Q) D A (fill Q (Joint.attach p w.1,w.2)) - 1))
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
      (excess v (ratio β ν X U (J ∪ Q) D A (fill Q (Joint.attach p y,x)) - 1)) ∂referenceLaw) ≤ b) :
    (∫⁻ y, ENNReal.ofReal (wallExcess β ν X U J D A (Joint.attach p y) Q v) ∂referenceLaw) ≤ b := by
  rw [wallExcess_lintegral ν X D A p v]
  exact (lintegral_mono h).trans (by simp)

theorem totalExcess_le {b c : ℝ≥0∞}
    (hw : ∀ x, (∫⁻ y, ENNReal.ofReal
      (excess v (ratio β ν X U (J ∪ Q) D A (fill Q (Joint.attach p y,x)) - 1)) ∂referenceLaw) ≤ b)
    (hm : ∀ i, (∫⁻ y, ENNReal.ofReal
      (excess v (innovation β ν X U J D A (Joint.attach p y) j i)) ∂referenceLaw) ≤ c) :
    (∫⁻ y, ENNReal.ofReal (totalExcess β ν X U J D A (Joint.attach p y) Q v j) ∂referenceLaw) ≤ b + c + c := by
  have hi (i : Fin 2) : Measurable fun y => ENNReal.ofReal
      (excess v (innovation β ν X U J D A (Joint.attach p y) j i)) :=
    ((continuous_excess v).measurable.comp
      ((measurable_innovation ..).comp (measurable_attach p))).ennreal_ofReal
  simp only [totalExcess,ENNReal.ofReal_add
    (add_nonneg (wallExcess_nonneg ..) (excess_nonneg ..)) (excess_nonneg ..),
    ENNReal.ofReal_add (wallExcess_nonneg ..) (excess_nonneg ..)]
  rw [lintegral_add_right _ (hi 1),lintegral_add_right _ (hi 0)]
  exact add_le_add (add_le_add (wallExcess_le ν X D A p v hw) (hm 0)) (hm 1)

end Joint

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
