module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Forecast
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! The exceptional wall decision can depend jointly on the exact wall
and all noisy answers already seen, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

variable {E : Set Magnetic.Sample}

namespace Exclusion
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exclusion

variable (e : Exclusion L Z D A E)
include e

theorem observe (h : History β ν U L Z D A) (X : ℝ)
    {f : Magnetic.Sample → ℝ} (hf : Measurable f) (hu : Magnetic.On (L ∪ Z) D A f)
    (hi : Integrable f (Magnetic.law ν X A)) :
    let g := fun p => ∫ z in (good E Z p)ᶜ, f (Magnetic.fill Z (p,z)) * (h.prior X p).d z
      ∂reference 2 Z
    Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) = ∫ p in E, f p ∂Magnetic.law ν X A := by
  have he : Magnetic.On (L ∪ Z) D A (E.indicator f) := by
    intro p q hs hn hm
    have hiff : p ∈ E ↔ q ∈ E := Iff.of_eq (e.uses p q hs hn hm)
    by_cases hx : p ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx), hu p q hs hn hm]
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
  have hr (p : Magnetic.Sample) :
      (∫ z, E.indicator f (Magnetic.fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z) =
      ∫ z in (good E Z p)ᶜ, f (Magnetic.fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z := by
    rw [← integral_indicator (e.measurable_good p).compl]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : Magnetic.fill Z (p,z) ∈ E <;> simp [good,hz]
  have ha := h.average X (hf.indicator e.measurable) he (hi.indicator e.measurable)
  dsimp only at ha
  simp only [hr, integral_indicator e.measurable] at ha
  exact ha

/-- The two versions of the wall prior give the same averaged bad
probability when applied to the same decision. -/
theorem probability (h : History β ν U L Z D A) (X : ℝ) :
    let f := fun p => (h.prior X p).share (good E Z p)ᶜ
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) = (Magnetic.law ν X A).real E := by
  have he := (Exclusion.observe e) h X (f := fun _ => 1) measurable_const
    (fun _ _ _ _ _ => rfl) (integrable_const _)
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Prior.share] using he

theorem excluded (h : History β ν U L Z D A) (h' : History β ν U (L ∪ P) Z D A) (X : ℝ) :
    let f := fun p => (h'.prior X p).excluded (h.prior X p) (good E Z p)
    Integrable f (Magnetic.law ν X A) ∧ (∫ p, f p ∂Magnetic.law ν X A) =
      ∫ p in E, gain β ν X U L P Z D A p ∂Magnetic.law ν X A := by
  have he := (Exclusion.observe (e.mono subset_union_left)) h' X (gain_measurable ..)
    (h.gain_on h' X) (gain_integrable ..)
  dsimp only at he
  simpa only [Prior.excluded, h.gain_fill h', Real.log_div ((h'.prior X _).pos _).ne'
    ((h.prior X _).pos _).ne', mul_comm] using he

end Exclusion

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

/-- A null set of observed inputs remains null in almost every old
history under the unconditioned product reference on fresh angles. -/
theorem History.fiber (h : History β ν U L Z D A)
    {f : Magnetic.Sample → ℝ} (hf : Measurable f) (hu : Magnetic.On (L ∪ Z) D A f)
    (hz : ∀ᵐ p ∂Magnetic.law ν X A, f p = 0) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z, f (Magnetic.fill Z (p,z)) = 0 := by
  let E := {p | f p ≠ 0}
  have e : Exclusion L Z D A E := by
    refine ⟨(measurableSet_eq_fun hf measurable_const).compl, ?_⟩
    intro p q hs hn hm
    exact congrArg (fun x => x ≠ 0) (hu _ _ hs hn hm)
  obtain ⟨hi, he⟩ := (Exclusion.probability e) h X
  have hz' : (Magnetic.law ν X A).real E = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp hz)
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun p => ((h.prior X p).share_mem (good E Z p)ᶜ).1) hi).mp (he.trans hz')
  filter_upwards [hzero] with p hp
  apply ae_iff.mpr
  by_contra hn
  have he' : (good E Z p)ᶜ = {z | ¬ f (Magnetic.fill Z (p,z)) = 0} := by
    ext z
    simp [good,E]
  have ht := (h.prior X p).share_pos (G := (good E Z p)ᶜ) (by rwa [he'])
  exact ht.ne' hp

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

namespace Exclusion
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exclusion

variable {E : Set Magnetic.Sample} (e : Exclusion L Z D A E)
include e

theorem good_measurable (h : History β ν U L Z D A) (X : ℝ) :
    Measurable (fun p => (h.prior X p).share (good E Z p)) := by
  let F := (Magnetic.fill Z ⁻¹' Eᶜ).indicator (fun p : Magnetic.Sample × Pattern 2 Z => (h.prior X p.1).d p.2)
  have hm : Measurable F := (h.prior_measurable X).indicator
    (Magnetic.measurable_fill Z e.measurable.compl)
  have he (p : Magnetic.Sample) : (h.prior X p).share (good E Z p) =
      ∫ z, F (p,z) ∂reference 2 Z := by
    rw [Prior.share, ← integral_indicator (e.measurable_good p)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : Magnetic.fill Z (p,z) ∈ E <;> simp [good,F,hz]
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem good_uses (h : History β ν U L Z D A) (X : ℝ) :
    Magnetic.On L D A (fun p => (h.prior X p).share (good E Z p)) := by
  intro p q hs hn hm
  dsimp only [Prior.share]
  rw [e.good_on p q hs hn hm]
  exact integral_congr_ae (ae_of_all _ fun z => h.prior_on X z p q hs hn hm)

/-- Conditional integration of a nonnegative weight on the good set.
The weight need not have a fixed bound. -/
theorem weighted_good (h : History β ν U L Z D A) (X : ℝ)
    {f : Magnetic.Sample → ℝ} (hf : Measurable f) (hu : Magnetic.On L D A f) :
    (∫⁻ p, ENNReal.ofReal ((h.prior X p).share (good E Z p) * f p) ∂Magnetic.law ν X A) =
      ∫⁻ p in Eᶜ, ENNReal.ofReal (f p) ∂Magnetic.law ν X A := by
  let g := Eᶜ.indicator (fun p => ENNReal.ofReal (f p))
  have hg := hf.ennreal_ofReal.indicator e.measurable.compl
  have hg' : Magnetic.On (L ∪ Z) D A g := by
    intro p q hs hn hm
    have hiff : p ∈ E ↔ q ∈ E := Iff.of_eq (e.uses p q hs hn hm)
    have he := hu p q (fun i hi => hs i (mem_union_left _ hi)) hn hm
    by_cases hx : p ∈ E
    · simp [g,hx,hiff.mp hx]
    simp [g,hx,mt hiff.mpr hx,he]
  rw [← lintegral_indicator e.measurable.compl, h.positive_average X hg hg']
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_mul ((h.prior X p).share_mem _).1, Prior.share,
    ofReal_integral_eq_lintegral_ofReal (h.prior X p).integrable.restrict
      (ae_of_all _ fun z => ((h.prior X p).pos z).le), ← lintegral_indicator (e.measurable_good p),
    ← lintegral_mul_const _ (((h.prior X p).cont.measurable.ennreal_ofReal).indicator
      (e.measurable_good p))]
  refine lintegral_congr fun z => ?_
  have he := hu (Magnetic.fill Z (p,z)) p (fill_same h.fixed p z) (fun _ _ => rfl) (fun _ _ => rfl)
  by_cases hz : Magnetic.fill Z (p,z) ∈ E <;> simp [good,hz,he,mul_comm]

end Exclusion

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
