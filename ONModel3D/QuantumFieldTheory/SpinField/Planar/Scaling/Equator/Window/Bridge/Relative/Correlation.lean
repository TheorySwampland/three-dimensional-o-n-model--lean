module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Orthogonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Predicting a spin after any subset of the distant true angles and
magnetic signs costs at most a constant times the matched forecast
after seeing all angles that occur in those reports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open NonGaussian.Bridge.Prediction (coord coord_cont)
open Ramp.Shell.Fisher (replaceState measurable_replaceState sample_integral)

theorem correlation (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ i ∈ A, i.2.1 ⊆ U)
    (hf : Continuous f) (hl : DependsOn f (U : Set Site)) (hb : ∀ ξ, |f ξ| ≤ 1)
    (k : ℕ) :
    let m := forecast ν X U J D A f
    (∫ p, m p^(k+1) ∂Magnetic.law ν X A) =
      ∫ p, m p^k * f p.1.1 ∂Magnetic.law ν X A := by
  intro m
  let H : Sample → ℝ := fun p => m p^k * f p.1.1
  have hm : Measurable m := measurable_forecast _ _ _ _ _ _ hf.measurable
  have ho := forecast_on ν X J hd ha hf.measurable hl
  have hH : Measurable H := (hm.pow_const k).mul (hf.measurable.comp measurable_fst.fst)
  have hu : On U D A H := by
    intro p q h₁ h₂ h₃
    exact congrArg₂ (· * ·) (congrArg (· ^ k) (ho _ _ (fun i hi => h₁ i (hj hi)) h₂ h₃)) (hl h₁)
  have hi : Integrable H (Magnetic.law ν X A) := by
    refine Integrable.of_bound hH.aestronglyMeasurable 1 (.of_forall fun p => ?_)
    unfold H
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    have hp : |m p| ≤ 1 :=
      Stress.Fixed.Construction.Posterior.Precision.abs_mean _ hb
    exact (mul_le_of_le_one_right (by positivity) (hb _)).trans
      (pow_le_one₀ (abs_nonneg _) hp)
  refine Eq.trans ?_ (sample_integral X hν hj hd ha hH hu hi).2
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h₁ : Measurable fun σ => m p^k * f σ := hf.measurable.const_mul _
  have h₂ : Measurable fun σ => H (replaceState (p,σ)) :=
    hH.comp (measurable_replaceState.comp measurable_prodMk_left)
  dsimp only
  rw [pow_succ]
  change m p^k * (∫ σ, f σ ∂(Magnetic.state ν X U J D A p).toMeasure) = _
  rw [← integral_const_mul,Magnetic.integral_state _ _ _ _ _ _ _ h₁,
    Magnetic.integral_state _ _ _ _ _ _ _ h₂]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : m (replaceState (p,fillRegion (U \ J) p.1.1 η)) = m p :=
    ho _ _ (Magnetic.replace_spins U J p η) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [H,he]
  rfl

theorem clip {k : ℕ} (hk : Even (k+1)) (a b : ℝ) :
    2 * (a^k * b) ≤ a^(k+1) + 2^(k+1) * b^(k+1) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow,
    ← hk.pow_abs a,← hk.pow_abs b,← mul_pow]
  rw [mul_left_comm]
  rcases le_total (2*|b|) |a| with h|h
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      ((pow_succ _ _).symm.le.trans (le_add_of_nonneg_right (by positivity)))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h k)
    (by positivity)).trans
    ((pow_succ _ _).symm.le.trans (le_add_of_nonneg_left (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
