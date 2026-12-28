module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The box sum supplies the predictor envelope without assuming a power-law limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono boxDensity one_le_boxSum)
open Thermal.Dose (arm OneArm)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {p A D : ℝ}
    {s t : ℕ}

/-- Root-mean-square magnetic unit with the convention for the zero-radius cube. -/
def magnetic (μ : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :=
  Real.sqrt (boxSum μ r / ((r:ℝ)+1)^3)

theorem magnetic_pos (hμ : IsFreeBoundaryState betaChi μ) (r : ℕ) : 0 < magnetic μ r :=
  Real.sqrt_pos.2 (div_pos (boxSum_pos hμ _) (by positivity))

theorem magnetic_sq (hμ : IsFreeBoundaryState betaChi μ) (r : ℕ) :
    magnetic μ r ^ 2 = boxSum μ r / ((r:ℝ)+1)^3 :=
  Real.sq_sqrt (div_nonneg (boxSum_pos hμ _).le (by positivity))

theorem volume (hμ : IsFreeBoundaryState betaChi μ) (D : ℝ) (r : ℕ) :
    ((r:ℝ)+1)^3 * (D * magnetic μ r)^2 = D^2 * boxSum μ r := by
  rw [mul_pow, magnetic_sq hμ, mul_left_comm, mul_div_cancel₀ _ (by positivity)]

theorem arm_envelope (hμ : IsFreeBoundaryState betaChi μ) (ha : OneArm μ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℕ, arm betaChi (box t) 0 ≤ D * magnetic μ t := by
  obtain ⟨B,hB,hh⟩ := ha
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hh.and (eventually_ge_atTop 1))
  let F (k : ℕ) := |arm betaChi (box k) 0| / magnetic μ k
  have hf (k : ℕ) : 0 ≤ F k := div_nonneg (abs_nonneg _) (magnetic_pos hμ _).le
  have hu := Finset.sum_nonneg (s := Finset.range n) fun k _ => hf k
  let D := 1 + Real.sqrt (8*B) + ∑ k ∈ Finset.range n, F k
  refine ⟨D,by dsimp [D]; linarith only [Real.sqrt_nonneg (8*B),hu],fun t => ?_⟩
  rcases le_or_gt n t with h|h
  · have ht : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr (hn t h).2
    have ht' : 0 < (t : ℝ) := zero_lt_one.trans_le ht
    have hm := magnetic_pos hμ t
    have hb : ((t:ℝ)+1)^3 ≤ 8*(t:ℝ)^3 := by
      simpa only [mul_pow,show (2:ℝ)^3 = 8 by norm_num] using
        pow_le_pow_left₀ (by positivity) (show (t:ℝ)+1 ≤ 2*t by linarith only [ht]) 3
    refine (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg (8*B)) hm.le)).trans
      (mul_le_mul_of_nonneg_right (show Real.sqrt (8*B) ≤ D by
        unfold D; linarith only [hu]) hm.le)
    rw [mul_pow,Real.sq_sqrt (by positivity),magnetic_sq hμ]
    refine (hn t h).1.trans ?_
    rw [boxDensity, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hX := boxSum_pos hμ t
    linarith only [mul_le_mul_of_nonneg_left hb (mul_pos hB hX).le]
  have he : F t ≤ ∑ k ∈ Finset.range n, F k :=
    Finset.single_le_sum (f := F) (fun k _ => hf k) (Finset.mem_range.mpr h)
  have he' : F t ≤ D := by unfold D; linarith only [he,Real.sqrt_nonneg (8*B)]
  exact (le_abs_self _).trans ((div_le_iff₀ (magnetic_pos hμ t)).mp he')

private theorem ratio_bound_raw (hμ : IsFreeBoundaryState betaChi μ)
    (hA : 0 < A) (hp : 0 ≤ p) (hb : ∀ R, NonGaussian.Charge.Regular (boxSum μ) p A R)
    (hst : s ≤ t) (ht : 1 ≤ t) :
    boxSum μ s ≤ A * (2:ℝ)^p * (((t:ℝ)+1)/(s+1))^(-p) * boxSum μ t := by
  let r := max 1 s
  have hs : s ≤ r := le_max_right ..
  have hu : (r:ℝ) ≤ s+1 := by exact_mod_cast (show r ≤ s+1 by unfold r; omega)
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have hv : 0 < (t:ℝ) := zero_lt_one.trans_le ht'
  have hx : (r:ℝ)/t ≤ 2 * (((t:ℝ)+1)/(s+1))⁻¹ := by
    rw [inv_div, ← mul_div_assoc, div_le_div_iff₀ hv (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (t:ℝ)+1),
      mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (s:ℝ)+1)]
  have h := Real.rpow_le_rpow (by positivity) hx hp
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)] at h
  refine (boxSum_mono hμ hs).trans ((hb t r (le_max_left ..)
    (max_le ht hst)).trans ?_)
  rw [mul_assoc A ((2:ℝ)^p)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA.le) (boxSum_pos hμ _).le

/-- The strict lower power for the susceptibility leaves a summable
fourth power for the one-spin estimate. -/
theorem magnetic_profile (hμ : IsFreeBoundaryState betaChi μ)
    (hA : 0 < A) (hp : 3/2 < p) (hp' : p ≤ 2)
    (hb : ∀ R, NonGaussian.Charge.Regular (boxSum μ) p A R) (hD : 1 ≤ D) :
    ∃ C : ℝ, Profile (fun t => D * magnetic μ t) C ((3-p)/2) := by
  let C := max 1 (A * (2:ℝ)^p)
  have hc : 1 ≤ C := le_max_left ..
  have hc' := zero_lt_one.trans_le hc
  have hd := zero_lt_one.trans_le hD
  have hi : 1 ≤ magnetic μ 0 := by
    refine le_of_sq_le_sq ?_ (magnetic_pos hμ _).le
    simpa only [magnetic_sq hμ,Nat.cast_zero,zero_add,one_pow,div_one] using
      (one_le_boxSum hμ 0)
  refine ⟨C,hc,by linarith only [hp'],by linarith only [hp],
    one_le_mul_of_one_le_of_one_le hD hi,fun t => mul_pos hd (magnetic_pos hμ t),
    fun {s t} hst => ?_⟩
  have ht := magnetic_pos hμ t
  rcases Nat.eq_zero_or_pos t with h|h
  · subst t
    have hs : s = 0 := by omega
    subst s
    simp only [Nat.cast_zero,zero_add,div_one,Real.one_rpow,mul_one]
    exact le_mul_of_one_le_left (mul_pos hd ht).le hc
  have hu := ratio_bound_raw hμ hA (by linarith only [hp]) hb hst h
  let r := ((t:ℝ)+1)/(s+1)
  have hr : 0 < r := by unfold r; positivity
  have hn : A * (2:ℝ)^p ≤ C^2 := (le_max_right ..).trans (le_self_pow₀ hc (by decide))
  have hx : magnetic μ s ^ 2 ≤ C^2 * r^(3-p) * magnetic μ t ^ 2 := by
    rw [magnetic_sq hμ, magnetic_sq hμ]
    have hy := hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hr.le (-p))) (boxSum_pos hμ t).le)
    refine (div_le_div_of_nonneg_right hy (by positivity : 0 ≤ ((s:ℝ)+1)^3)).trans_eq ?_
    rw [show (3:ℝ)-p = 3+ -p by ring,Real.rpow_add hr,Real.rpow_ofNat]
    unfold r
    field_simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow (C * _), mul_pow C, mul_pow D,
    ← Real.rpow_mul_natCast hr.le,show (3-p)/2 * ((2:ℕ):ℝ) = 3-p by push_cast; ring]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg D)).trans_eq (by unfold r; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
