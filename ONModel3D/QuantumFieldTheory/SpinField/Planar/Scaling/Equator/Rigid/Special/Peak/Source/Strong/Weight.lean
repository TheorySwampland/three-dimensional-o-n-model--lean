module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Allocate half of the positive collision exponent to control the innermost disk. On the remaining disk the sixth power pays for the change to the integrable weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {r : ℝ}

theorem shape_small (hη : η ≤ 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    shape η r = r^(η-5) :=
  max_eq_right (one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (by linarith only [hη]))

theorem shape_large (hη : η ≤ 1) (hr : 1 ≤ r) : shape η r = 1 :=
  max_eq_left (rpow_le_one_of_one_le_of_nonpos hr (by linarith only [hη]))

theorem weight_pos (η : ℝ) (hr : 0 < r) : 0 < contactWeight η r := by
  unfold contactWeight
  split <;> positivity

theorem shape_le (hη : η ∈ Ioc (0:ℝ) 1) (hR : 1 ≤ R) (hr : r ∈ Ioc (0:ℝ) R) :
    shape η r ≤ R^6*contactWeight (η/2) r := by
  have hp := hr.1
  by_cases h : r ≤ 1
  · rw [shape_small hη.2 ⟨hp,h⟩,contactWeight,ite_eq_left h]
    exact (rpow_le_rpow_of_exponent_ge hp h (by linarith only [hη.1] :
      η/2-5 ≤ η-5)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR))
  rw [shape_large hη.2 (le_of_not_ge h),contactWeight,ite_eq_right h,
    ← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _),one_mul]
  exact pow_le_pow_left₀ hp.le hr.2 _

theorem collision_choice (hη : 0 < η) (N : ℕ) :
    ∃ q : ℕ, ∀ᶠ R : ℝ in atTop, ∀ r > (0:ℝ), r ≤ 2*(R^q)⁻¹ →
      r ≤ 1 ∧ r^(η/2) ≤ (R^(N+1))⁻¹ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (((N+1:ℕ):ℝ)/(η/2))
  have he := (div_lt_iff₀ (half_pos hη)).mp hj
  refine ⟨j+1,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  intro r hr hx
  have hp : 1 ≤ R := by linarith only [hR]
  rw [pow_succ,mul_inv_rev,← mul_assoc] at hx
  have hy : r ≤ (R^j)⁻¹ := hx.trans (mul_le_of_le_one_left (by positivity)
    (by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact hR))
  refine ⟨hy.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp)),?_⟩
  refine (rpow_le_rpow hr.le hy (half_pos hη).le).trans ?_
  rw [inv_rpow (by positivity),← rpow_natCast_mul (by positivity : 0 ≤ R)]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact (rpow_natCast R (N+1)).symm.le.trans (rpow_le_rpow_of_exponent_le hp he.le)

theorem small_weight (hη : η ≤ 1) (hp : 0 < r) (hr : r ≤ 1)
    (hs : r^(η/2) ≤ (R^(N+1))⁻¹) :
    shape η r ≤ (R^(N+1))⁻¹ * contactWeight (η/2) r := by
  rw [shape_small hη ⟨hp,hr⟩,contactWeight,ite_eq_left hr]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs
    (rpow_nonneg hp.le (η/2-5)))
  rw [← rpow_add hp]
  congr 1
  ring

theorem scale_weight (hη : η ∈ Ioc (0:ℝ) 1) (hR : 1 ≤ R) (hr : r ∈ Ioc (0:ℝ) R)
    (N : ℕ) :
    (R^(N+8))⁻¹ * shape η r ≤ (R^(N+1))⁻¹ * contactWeight (η/2) r := by
  refine (mul_le_mul_of_nonneg_left (shape_le hη hR hr)
    (by positivity : 0 ≤ (R^(N+8))⁻¹)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ hr.1).le
  rw [inv_mul_eq_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hR (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
