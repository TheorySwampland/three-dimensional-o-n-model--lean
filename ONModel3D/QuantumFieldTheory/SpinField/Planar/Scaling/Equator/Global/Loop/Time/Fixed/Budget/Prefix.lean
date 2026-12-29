module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Law
import Mathlib.Tactic.Linarith

/-! One relative aperture and the cost of its lower interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open scoped Topology

open Potential.Power (law support probability)
open UniqueCFT.Selection.FiniteArm

variable {p v : ℝ} {f : ℝ → ℝ}

theorem mass (hp : 0 < p) (hv : v ∈ Ioc (0:ℝ) 1) :
    (law p).real (Ioc 0 v) = v^p := by
  have hi := (integrable_power (show -1 < p-1 by linarith only [hp]) hv.1.le).const_mul p
  have hn : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) v)), 0 ≤ p*z^(p-1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun z hz =>
      mul_nonneg hp.le (rpow_nonneg hz.1.le _)
  have hsub : Ioc (0:ℝ) v ⊆ Ioc 0 1 := Ioc_subset_Ioc le_rfl hv.2
  rw [measureReal_def,law,withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_power_density hp hv.1.le,ENNReal.toReal_ofReal (rpow_nonneg hv.1.le _)]

theorem «prefix» (hp : 0 < p) (hv : v ∈ Ioc (0:ℝ) 1)
    (hi : Integrable f (law p)) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ f z)
    (hm : AntitoneOn f (Ioc 0 1)) : v^p * f v ≤ ∫ z, f z ∂law p := by
  let _ := probability hp
  have hc := (integrable_const (μ := law p) (f v)).indicator
    (measurableSet_Ioc (a := (0:ℝ)) (b := v))
  have ht := integral_mono_ae hc hi (by
    filter_upwards [support p] with z hz
    by_cases ht : z ∈ Ioc (0:ℝ) v
    · rw [indicator_of_mem ht]
      exact hm hz hv ht.2
    rw [indicator_of_notMem ht]
    exact hn z hz)
  rwa [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mass hp hv] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
