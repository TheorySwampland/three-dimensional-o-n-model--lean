module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Budget
import Mathlib.Tactic.Ring

/-! Likelihood comparison between nested mixed histories when the
initial record already includes white noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open Magnetic (density density_on density_pos)

variable {B : Finset Tag} {K : Finset White.Tag}

/-- Conditional log density of the terminal against the product
sphere reference of its unrevealed coordinates. -/
def forecast (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :=
  Real.log (density ν X U (L ∪ P) D A p) - Real.log (density ν X U L D A p)

theorem forecast_measurable (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) :
    Measurable (forecast ν X U L P D A) :=
  (Magnetic.measurable_density ..).log.sub (Magnetic.measurable_density ..).log

theorem forecast_integrable (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A B : Finset Tag) :
    Integrable (forecast ν X U L P D A) (Magnetic.law ν X B) :=
  (Magnetic.log_integrable ..).sub (Magnetic.log_integrable ..)

theorem gain_eq (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :
    gain ν X U L P Z D A p =
      forecast ν X U (L ∪ Z) P D A p - forecast ν X U L P D A p := by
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

variable (h : History ν U L P D A)
include h

theorem forecast_on (X : ℝ) : On (L ∪ P) D A (forecast ν X U L P D A) := by
  intro p q hs hn hm
  unfold forecast
  rw [density_on ν X _ h.white h.trial p q hs hn hm,
    density_on ν X L h.white h.trial p q (fun i hi => hs i (mem_union_left _ hi)) hn hm]

theorem forecast_exp (X : ℝ) (p : Sample) (y : Pattern 2 P) :
    Real.exp (forecast ν X U L P D A (fill P (p,y))) = (h.prior X p).d y := by
  rw [forecast, Real.exp_sub, Real.exp_log (density_pos ..), Real.exp_log (density_pos ..),
    density_on ν X L h.white h.trial (fill P (p,y)) p (fill_same h.fixed p y)
      (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- Replacing a prediction by one using a shorter history produces
an exponential likelihood test of mean one. The shorter history may
retain any subset of the original magnetic and white letters. -/
theorem shorter (g : History ν U J P K B)
    (hj : J ⊆ L) (hk : K ⊆ D) (hb : B ⊆ A) (X : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp
      (forecast ν X U J P K B p - forecast ν X U L P D A p)) ∂Magnetic.law ν X A) = 1 := by
  let f := fun p => ENNReal.ofReal (Real.exp
    (forecast ν X U J P K B p - forecast ν X U L P D A p))
  have hf : Measurable f :=
    ((forecast_measurable ..).sub (forecast_measurable ..)).exp.ennreal_ofReal
  have hu : On (L ∪ P) D A f := by
    intro p q hs hn hm
    unfold f
    rw [h.forecast_on X p q hs hn hm, g.forecast_on X p q
      (fun i hi => hs i (union_subset_union hj (Subset.refl _) hi))
      (fun i hi => hn i (hk hi)) (fun i hi => hm i (hb hi))]
  have he (p : Sample) (y : Pattern 2 P) :
      f (fill P (p,y)) * ENNReal.ofReal ((h.prior X p).d y) =
        1 * ENNReal.ofReal ((g.prior X p).d y) := by
    unfold f
    rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [Real.exp_sub, g.forecast_exp, h.forecast_exp, div_mul_cancel₀ _ ((h.prior X p).pos _).ne']
  simpa only [lintegral_one, measure_univ] using
    h.normalized X hf hu (g := fun _ => 1) (g.prior X) he

theorem shorter_event (g : History ν U J P K B)
    (hj : J ⊆ L) (hk : K ⊆ D) (hb : B ⊆ A) (X : ℝ) (E : Set Sample) :
    (∫ p in E, forecast ν X U J P K B p ∂Magnetic.law ν X A) -
      (∫ p in E, forecast ν X U L P D A p ∂Magnetic.law ν X A) ≤
      2 * Real.sqrt ((Magnetic.law ν X A).real E) := by
  rw [← integral_sub (forecast_integrable ..).restrict (forecast_integrable ..).restrict]
  exact event_log ((forecast_integrable ..).sub (forecast_integrable ..))
    (h.shorter g hj hk hb X) E

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
