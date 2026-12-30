module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Budget
import Mathlib.Tactic.Ring

/-! Likelihood comparison between nested mixed histories when the
initial record already includes white noise, in every row. -/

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

namespace History
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

variable (h : History β ν U L Z D A)
include h

/-- The nonnegative version allows costs that have not been shown
integrable yet, including likelihood ratios and the cost of a flag. -/
theorem positive_average (X : ℝ) {f : Magnetic.Sample → ℝ≥0∞} (hf : Measurable f)
    (hu : Magnetic.On (L ∪ Z) D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) =
      ∫⁻ p, ∫⁻ z, f (Magnetic.fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z)
        ∂reference 2 Z ∂Magnetic.law ν X A := by
  let g := fun p => f p * ENNReal.ofReal (Magnetic.density β ν X U (L ∪ Z) D A p)
  have hg : Measurable g := hf.mul (Magnetic.measurable_density ..).ennreal_ofReal
  let t := fun p => ∫⁻ z, f (Magnetic.fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z)
      ∂reference 2 Z
  have ht : Measurable t :=
    ((hf.comp (Magnetic.measurable_fill Z)).mul
      (h.prior_measurable X).ennreal_ofReal).lintegral_prod_right'
  have ht' : Magnetic.On L D A t := by
    intro p q hs hn hm
    apply lintegral_congr
    intro z
    exact congrArg₂ (· * ·) (hu _ _ (fill_union hs z) hn hm)
      (congrArg ENNReal.ofReal (h.prior_on X z p q hs hn hm))
  have hr := Magnetic.refresh_fill Z
  rw [Magnetic.observed X h.window h.enlarged h.white h.trial hf hu,
    Magnetic.observed X h.window h.inside h.white h.trial ht ht',
    ← hr.lintegral_comp hg,
    lintegral_prod (fun v => g (Magnetic.fill Z v)) (hg.comp hr.measurable).aemeasurable]
  refine lintegral_congr fun p => ?_
  dsimp only [t]
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  dsimp only [g]
  rw [mul_assoc, ← ENNReal.ofReal_mul ((h.prior X p).pos z).le,
    prior_eq, Magnetic.nextDensity, div_mul_cancel₀ _ (Magnetic.density_pos ..).ne']

/-- A posterior likelihood can be replaced inside an exponential
test by any normalized density depending on the previous record. -/
theorem normalized (X : ℝ) {f : Magnetic.Sample → ℝ≥0∞} (hf : Measurable f)
    (hu : Magnetic.On (L ∪ Z) D A f) {g : Magnetic.Sample → ℝ≥0∞}
    (r : Magnetic.Sample → Prior (reference 2 Z))
    (h₀ : ∀ p z, f (Magnetic.fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z) =
        g p * ENNReal.ofReal ((r p).d z)) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) = ∫⁻ p, g p ∂Magnetic.law ν X A := by
  rw [h.positive_average X hf hu]
  refine lintegral_congr fun p => ?_
  simp_rw [h₀ p]
  rw [lintegral_const_mul _ (r p).cont.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (r p).integrable
      (ae_of_all _ fun z => ((r p).pos z).le), (r p).mass, ENNReal.ofReal_one, mul_one]

end History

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

variable {B : Finset Magnetic.Tag} {K : Finset White.Tag}

variable (β) in
/-- Conditional log density of the terminal against the product
sphere reference of its unrevealed coordinates. -/
def forecast (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :=
  Real.log (Magnetic.density β ν X U (L ∪ P) D A p) - Real.log (Magnetic.density β ν X U L D A p)

theorem forecast_measurable (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) :
    Measurable (forecast β ν X U L P D A) :=
  (Magnetic.measurable_density ..).log.sub (Magnetic.measurable_density ..).log

theorem forecast_integrable (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A B : Finset Magnetic.Tag) :
    Integrable (forecast β ν X U L P D A) (Magnetic.law ν X B) :=
  (Magnetic.log_integrable ..).sub (Magnetic.log_integrable ..)

theorem gain_eq (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    gain β ν X U L P Z D A p =
      forecast β ν X U (L ∪ Z) P D A p - forecast β ν X U L P D A p := by
  simp only [gain,Magnetic.logChange,
    Real.log_div (Magnetic.conditional_pos ..).ne' (Magnetic.conditional_pos ..).ne',
    Magnetic.log_conditional,Magnetic.truth_record]
  have he (V : Finset Site) : Magnetic.labels (White.labels V D) A ∪ Magnetic.old (truth Z) =
      Magnetic.labels (White.labels (V ∪ Z) D) A :=
    (union_comm _ _).trans (Magnetic.truth_record ..)
  simp only [he, Magnetic.score, Magnetic.likelihood_labels, forecast,
    show L ∪ P ∪ Z = L ∪ Z ∪ P by ac_rfl]
  ring

namespace History
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

variable (h : History β ν U L P D A)
include h

theorem forecast_on (X : ℝ) : Magnetic.On (L ∪ P) D A (forecast β ν X U L P D A) := by
  intro p q hs hn hm
  unfold forecast
  rw [Magnetic.density_on ν X _ h.white h.trial p q hs hn hm,
    Magnetic.density_on ν X L h.white h.trial p q (fun i hi => hs i (mem_union_left _ hi)) hn hm]

theorem forecast_exp (X : ℝ) (p : Magnetic.Sample) (y : Pattern 2 P) :
    Real.exp (forecast β ν X U L P D A (Magnetic.fill P (p,y))) = (h.prior X p).d y := by
  rw [forecast, Real.exp_sub, Real.exp_log (Magnetic.density_pos ..), Real.exp_log (Magnetic.density_pos ..),
    Magnetic.density_on ν X L h.white h.trial (Magnetic.fill P (p,y)) p (fill_same h.fixed p y)
      (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- Replacing a prediction by one using a shorter history produces
an exponential likelihood test of mean one. The shorter history may
retain any subset of the original magnetic and white letters. -/
theorem shorter (g : History β ν U J P K B)
    (hj : J ⊆ L) (hk : K ⊆ D) (hb : B ⊆ A) (X : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp
      (forecast β ν X U J P K B p - forecast β ν X U L P D A p)) ∂Magnetic.law ν X A) = 1 := by
  let f := fun p => ENNReal.ofReal (Real.exp
    (forecast β ν X U J P K B p - forecast β ν X U L P D A p))
  have hf : Measurable f :=
    ((forecast_measurable ..).sub (forecast_measurable ..)).exp.ennreal_ofReal
  have hu : Magnetic.On (L ∪ P) D A f := by
    intro p q hs hn hm
    unfold f
    rw [h.forecast_on X p q hs hn hm, g.forecast_on X p q
      (fun i hi => hs i (union_subset_union hj (Subset.refl _) hi))
      (fun i hi => hn i (hk hi)) (fun i hi => hm i (hb hi))]
  have he (p : Magnetic.Sample) (y : Pattern 2 P) :
      f (Magnetic.fill P (p,y)) * ENNReal.ofReal ((h.prior X p).d y) =
        1 * ENNReal.ofReal ((g.prior X p).d y) := by
    unfold f
    rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [Real.exp_sub, g.forecast_exp, h.forecast_exp, div_mul_cancel₀ _ ((h.prior X p).pos _).ne']
  simpa only [lintegral_one, measure_univ] using
    h.normalized X hf hu (g := fun _ => 1) (g.prior X) he

theorem shorter_event (g : History β ν U J P K B)
    (hj : J ⊆ L) (hk : K ⊆ D) (hb : B ⊆ A) (X : ℝ) (E : Set Magnetic.Sample) :
    (∫ p in E, forecast β ν X U J P K B p ∂Magnetic.law ν X A) -
      (∫ p in E, forecast β ν X U L P D A p ∂Magnetic.law ν X A) ≤
      2 * Real.sqrt ((Magnetic.law ν X A).real E) := by
  rw [← integral_sub (forecast_integrable ..).restrict (forecast_integrable ..).restrict]
  exact event_log ((forecast_integrable ..).sub (forecast_integrable ..))
    (h.shorter g hj hk hb X) E

end History

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
