module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At one fixed opening, both weights for the isolated shoulder are
bounded by the same power-law angular weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

open Solo (far near)

theorem far_weight {β θ : ℝ} (hp : p ∈ Ioc (0:ℝ) (1/12)) (hβ : β ∈ Ioc (0:ℝ) 1)
    (hθ : θ ∈ Ioo (0:ℝ) (π/2)) : far β θ ≤ (4096/β)*q p 1 θ := by
  have hβ' := hβ.1
  have hv : 0 ≤ q p 1 θ := le_min
    (rpow_nonneg (div_nonneg hθ.1.le zero_le_one) _) zero_le_one
  by_cases h : β/64 ≤ θ
  · have hu : β/64 ≤ q p 1 θ := by
      unfold q
      rw [div_one]
      refine le_min ?_ (by linarith only [hβ.2])
      exact (show β/64 ≤ (β/64)^p by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge
          (by positivity : 0 < β/64) (by linarith only [hβ.2] : β/64 ≤ 1)
          (by linarith only [hp.2] : p ≤ 1)).trans
        (rpow_le_rpow (by positivity) h hp.1.le)
    refine (le_abs_self _).trans ((Solo.far_bound hβ hθ).trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ hβ']
    linarith only [hu]
  rw [far,ite_eq_right h]
  exact mul_nonneg (by positivity) hv

theorem near_weight {β θ : ℝ} (hp : p ∈ Ioc (0:ℝ) (1/12)) (hβ : β ∈ Ioc (0:ℝ) 1)
    (hθ : θ ∈ Ioo (0:ℝ) (π/2)) : near β θ ≤ q p 1 θ := by
  rw [q,div_one,near]
  split
  next h =>
    have h₁ : θ ≤ 1 := by linarith only [h,hβ.2]
    exact le_min (rpow_le_rpow_of_exponent_ge hθ.1 h₁ hp.2)
      (rpow_le_one hθ.1.le h₁ (by norm_num))
  exact le_min (rpow_nonneg hθ.1.le _) zero_le_one

theorem signal_compare (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {g : ℝ → ℝ} {B C : ℝ} (hg : Measurable g)
    (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |g θ| ≤ B)
    (hu : ∀ θ ∈ Ioo (0:ℝ) (π/2), g θ ≤ C*q p 1 θ) (t : ℝ) :
    smooth α (signal (entropy ν) g) t ≤ C*smooth α (retained (entropy ν) p) t := by
  have hs := Plane.strip hν
  have hw := Solo.Signal.weighted hs (Plane.reflection hν) ha (Prefix.straight hν ha t) hg hb
  rw [← Solo.smooth_scale]
  refine Solo.smooth_mono ha hw ((retained_weighted hν ha p t).scale _) ?_
  intro u
  have hq := Solo.Profile.integrable hs (Solo.q_measurable measurable_const
    measurable_const measurable_id) (fun _ h => Solo.q_bound p one_pos h) u
  rw [retained,signal,signal,← integral_const_mul]
  refine setIntegral_mono_on (Solo.Profile.integrable hs hg hb u)
    (hq.const_mul _) measurableSet_Ioo ?_
  intro θ hθ
  have hv := UniqueCFT.Selection.WingMotion.charge_nonneg hs (exp_pos u)
    (show θ ∈ Ioo (0:ℝ) π from ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu θ hθ) (mul_nonneg zero_le_two hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
