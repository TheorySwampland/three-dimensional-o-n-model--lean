module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate the clock of a positive path functional. The lower
order may be zero for a site start or one for a field start. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open Time.Average (moment)

variable {V : Type} {μ : Trail.Weight V →ₗ[ℝ] ℝ} {P : Site → V} {B : Finset Site}
    {b k m : ℕ} {d Z : ℝ}

theorem interpolate (hμ : Monotone μ) (hd : 0 < d) (hZ : 0 ≤ Z)
    (hk : 1 ≤ k) (hb : b ≤ k) (hm : k ≤ m)
    (h₀ : moment μ P B b ≤ Z*d^b) (h₁ : moment μ P B m ≤ Z*d^m) :
    moment μ P B k ≤ Z*(2*d)^k := by
  let X := Trail.duration B P
  have he : (d^k)⁻¹ • X^k ≤ (d^b)⁻¹ • X^b + (d^m)⁻¹ • X^m := by
    intro q
    change ((d^k)⁻¹ • X^k) q ≤ ((d^b)⁻¹ • X^b + (d^m)⁻¹ • X^m) q
    simp only [ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,inv_mul_eq_div,← div_pow]
    have hn : 0 ≤ X q / d := div_nonneg (Trail.duration_nonneg B P q) hd.le
    rcases le_total (X q / d) 1 with h|h
    · exact le_add_of_le_of_nonneg (pow_le_pow_of_le_one hn h hb) (pow_nonneg hn m)
    exact le_add_of_nonneg_of_le (pow_nonneg hn b) (pow_le_pow_right₀ h hm)
  have ht := hμ he
  simp only [map_add,map_smul,smul_eq_mul,inv_mul_eq_div] at ht
  have h₂ : Z+Z ≤ Z*2^k := by
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_two (Nat.ne_of_gt hk)) hZ
  have hu : moment μ P B k / d^k ≤ Z*2^k :=
    ht.trans ((add_le_add ((div_le_iff₀ (pow_pos hd b)).mpr h₀)
      ((div_le_iff₀ (pow_pos hd m)).mpr h₁)).trans h₂)
  rw [mul_pow,← mul_assoc]
  exact (div_le_iff₀ (pow_pos hd k)).mp hu

theorem moment_le_mass (hμ : Monotone μ) (P : Site → V) (B : Finset Site) (k : ℕ) :
    moment μ P B k ≤ μ 1 * (B.card:ℝ)^k := by
  have he : Trail.duration B P ^ k ≤ ((B.card:ℝ)^k) • (1 : Trail.Weight V) := by
    intro q
    change (Trail.duration B P ^ k) q ≤ (((B.card:ℝ)^k) • (1 : Trail.Weight V)) q
    rw [ContinuousMap.pow_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact pow_le_pow_left₀ (Trail.duration_nonneg B P q) (Time.Average.duration_le P B q) k
  rw [mul_comm]
  simpa only [moment,map_smul,smul_eq_mul] using hμ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
