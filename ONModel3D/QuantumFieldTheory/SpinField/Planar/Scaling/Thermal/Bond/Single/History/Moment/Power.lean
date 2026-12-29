module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First

/-! Control a high moment of the sum by the individual high
moments and lower mixed moments at two different centers. The
order is chosen after fixing the exponent in the mirror record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {I : Type} [Fintype I] [DecidableEq I]

def cross (q : ℕ) (f : I → ℝ) (i j : I) :=
  if i = j then 0 else |f i|^q * |f j|

omit [Fintype I] in
theorem cross_nonneg (q : ℕ) (f : I → ℝ) (i j : I) : 0 ≤ cross q f i j := by
  unfold cross
  split <;> positivity

theorem expansion [Nonempty I] (q : ℕ) (f : I → ℝ) :
    |∑ i, f i|^(q+1) ≤ ∑ i, |f i|^(q+1) +
      (q+1:ℝ) * (Fintype.card I : ℝ)^q * ∑ i, ∑ j, cross q f i j := by
  let S := ∑ i, |f i|
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |f j|) Finset.univ_nonempty
  have h₁ : |f i| ≤ S := Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hi
  have h₂ : S ≤ Fintype.card I * |f i| := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hmax
  have h₃ : ∑ j, cross q f i j = |f i|^q * (S - |f i|) := by
    have he (j) : cross q f i j = |f i|^q * |f j| -
        (if i = j then |f i|^q * |f i| else 0) := by
      by_cases h : i = j <;> simp [cross, h]
    simp only [he, S, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, hi, ite_true]
    ring
  have h₄ : ∑ j, cross q f i j ≤ ∑ k, ∑ j, cross q f k j :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => cross_nonneg q f k j)) hi
  have h₅ : |f i|^(q+1) ≤ ∑ j, |f j|^(q+1) :=
    Finset.single_le_sum (f := fun j => |f j|^(q+1)) (fun _ _ => by positivity) hi
  have h₆ : S^q ≤ (Fintype.card I:ℝ)^q * |f i|^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ((abs_nonneg _).trans h₁) h₂ _
  refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (q+1)).trans ?_
  refine (power_tangent (abs_nonneg _) h₁ q).trans (add_le_add h₅ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  rw [h₃]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (by positivity))
    (sub_nonneg.mpr h₁)).trans_eq (by ring)

variable {q r R : ℕ} {X : Observable} {δ : ℝ}

theorem lower (hX : Local r X) (q : ℕ) (hd : 0 < δ) :
    normMoment r q X ≤ δ * normMoment r (q+1) X + (δ⁻¹)^q := by
  have hi := ((hX.int_pow r (q+1)).const_mul δ).add (integrable_const ((δ⁻¹)^q))
  have hh (ω) : |X ω|^q ≤ δ * |X ω|^(q+1) + (δ⁻¹)^q := by
    by_cases h : |X ω| ≤ δ⁻¹
    · exact (pow_le_pow_left₀ (abs_nonneg _) h q).trans (le_add_of_nonneg_left (by positivity))
    rw [pow_succ, mul_left_comm]
    exact (le_mul_of_one_le_right (by positivity)
      ((inv_le_iff_one_le_mul₀ hd).mp (le_of_not_ge h) |>.trans_eq
        (mul_comm _ _))).trans (le_add_of_nonneg_right (by positivity))
  refine (integral_mono (hX.int_pow _ _) hi hh).trans_eq ?_
  rw [integral_add' ((hX.int_pow _ _).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  rfl

theorem project (hr : 0 < r) (hX : IsBoundedObservable X) (q : ℕ) :
    normMoment r (q+1) (wall r X) ≤ normMoment r (q+1) X := by
  have h₁ : DependsOn (fun _ : SpinConfiguration 2 => (1:ℝ)) (cubeWall r : Set Site) :=
    fun _ _ _ => rfl
  have hh := power_wall (by omega : 2 ≤ 2 * (q+1)) hr hX (.of_continuous continuous_const)
    h₁ (fun _ => zero_le_one)
  simpa only [power_twice, mul_one] using! hh

theorem twelve (hX : Local r X) (hq : 12 ≤ q+1) :
    normMoment r 12 X ≤ 1 + normMoment r (q+1) X := by
  have hi := (integrable_const (μ := (freeCube r).toMeasure) (1:ℝ)).add (hX.int_pow r (q+1))
  refine (integral_mono (hX.int_pow r 12) hi ?_).trans ?_
  · intro ω
    change |X ω|^12 ≤ 1 + |X ω|^(q+1)
    rcases le_total |X ω| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hq).trans (le_add_of_nonneg_left zero_le_one)
  rw [integral_add' (integrable_const _) (hX.int_pow _ _), integral_const, probReal_univ, one_smul]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
