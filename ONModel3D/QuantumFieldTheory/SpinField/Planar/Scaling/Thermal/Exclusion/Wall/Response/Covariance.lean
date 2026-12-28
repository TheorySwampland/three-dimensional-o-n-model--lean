module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! Cubic symmetry identifies the norm on the third-coordinate
mirror with the measured transverse thermal unit. A cubic upper
power for inverse units suffices for uniform mean control. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (integral_signedPermutation prediction_smul prediction_nonneg)

private def rotate : Site → Site :=
  signedPermutation (Equiv.swap 1 2) (Stress.direction ∘ fun _ => true)

private theorem rotate_tip (n : ℕ) (x : Site) (hx : x 1 = 0) (hy : x 2 = 0) :
    rotate (Pi.single 1 (↑(2*n) : ℤ) + x) = axisReflection 2 (2*n) x := by
  funext i
  fin_cases i <;> norm_num [rotate, signedPermutation, Stress.direction, axisReflection,
    Function.update, Equiv.swap_apply_def, Pi.single_apply, hx, hy, Fin.ext_iff]

theorem mirror_bond (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    mirror ν (Unit.U ν 0) n = Unit.p ν (2*n) := by
  let z : Site := Pi.single 1 (↑(2*n) : ℤ)
  have h₀ : rotate 0 = 0 := by ext; simp [rotate,signedPermutation]
  have h₁ : rotate (Pi.single 0 1) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> norm_num [rotate,signedPermutation,Stress.direction,Equiv.swap_apply_def,
      Pi.single_apply,Fin.ext_iff]
  have h₂ : rotate z = axisReflection 2 (2*n) 0 := by
    simpa only [add_zero] using rotate_tip n 0 rfl rfl
  have h₃ : rotate (z + Pi.single 0 1) = axisReflection 2 (2*n) (Pi.single 0 1) :=
    rotate_tip n _ (by simp) (by simp)
  have ht := (NonGaussian.Threshold.state_of_free hν).stationary
  have hi := integral_signedPermutation (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap 1 2) (fun _ => true)
    ((Unit.U ν 0).continuous.measurable.mul (Unit.U ν z).continuous.measurable)
  rw [mirror,Unit.p,Unit.heatCov_eq]
  apply congrArg Real.sqrt
  refine Eq.trans ?_ hi
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change Unit.U ν 0 σ * Unit.U ν 0 (σ ∘ axisReflection 2 (2*n)) =
    Unit.U ν 0 (σ ∘ rotate) * Unit.U ν z (σ ∘ rotate)
  simp only [Unit.U, ContinuousMap.sub_apply, ContinuousMap.const_apply, readings_bondValue ht,
    bondValue_apply, Function.comp_apply, target, zero_add, h₀, h₁, h₂, h₃]

theorem cubic (hν : IsFreeBoundaryState betaChi ν)
    {S : LatticeFamily} {p : RealTest} {s : Set ℝ} (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4) :
    ∃ A > (0:ℝ), ∀ t r : ℕ, 0 < t → t ≤ r →
      (t : ℝ)^3 * Unit.p ν t ≤ A * ((r : ℝ)^3 * Unit.p ν r) := by
  obtain ⟨d,c,_,hd,hc,h⟩ := hs.lower_power hν hS hp he
  refine ⟨c⁻¹,by positivity,fun t r ht htr => ?_⟩
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (ht.trans_le htr)
  have ha : (t : ℝ) / r ≤ 1 := (div_le_one hr).mpr (by exact_mod_cast htr)
  have hpow : ((t : ℝ) / r)^3 ≤ ((t : ℝ) / r)^d := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ha (by linarith only [hd])
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le)
    (Unit.p_nonneg ν t)).trans (h t r ht htr)
  rw [div_pow] at h₁
  field_simp at h₁ ⊢
  linarith only [h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
