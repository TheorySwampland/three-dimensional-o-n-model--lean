module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Ring
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-! Normalize a positive trace by the period using the antitonicity of power means
for counting measure. The resulting inequality uses only natural exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

theorem trace_sum (h : A.PosSemidef) (n : ℕ) :
    (A ^ n).trace = ∑ i, (h.isHermitian.eigenvalues i) ^ n := by
  conv_lhs =>
    rw [h.isHermitian.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
      _root_.Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      _root_.Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rfl

theorem trace_power_le (h : A.PosSemidef) (hr : 0 < r) (hk : r ≤ k) :
    (A ^ k).trace ^ r ≤ (A ^ r).trace ^ k := by
  let t : ℝ := k / (r : ℝ)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have ht : 1 ≤ t := (one_le_div hr').mpr (by exact_mod_cast hk)
  have he : (r:ℝ)*t = k := mul_div_cancel₀ _ hr'.ne'
  have h₁ : (A ^ k).trace ≤ (A ^ r).trace ^ t := by
    rw [trace_sum h, trace_sum h]
    have ha := Real.sum_rpow_le_rpow_sum Finset.univ
      (fun i _ => pow_nonneg (h.eigenvalues_nonneg i) r) ht
    simpa only [← Real.rpow_natCast_mul (h.eigenvalues_nonneg _), he, Real.rpow_natCast] using ha
  have h₂ := pow_le_pow_left₀ (h.pow k).trace_nonneg h₁ r
  rwa [← Real.rpow_mul_natCast (h.pow r).trace_nonneg, mul_comm t, he, Real.rpow_natCast] at h₂

omit [DecidableEq I] in
theorem gram (Q : Matrix I I ℝ) : (Q * Qᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose Q

theorem trace_even_le (h : Aᵀ = A) (hr : 0 < r) (hk : r ≤ k)
    (her : Even r) (hek : Even k) : (A ^ k).trace ^ r ≤ (A ^ r).trace ^ k := by
  obtain ⟨i, rfl⟩ := her
  obtain ⟨j, rfl⟩ := hek
  have ha : (A^2).PosSemidef := by simpa only [h, sq] using gram A
  have ht := pow_le_pow_left₀ (pow_nonneg (ha.pow j).trace_nonneg i)
    (trace_power_le ha (by omega : 0 < i) (by omega : i ≤ j)) 2
  simpa only [← pow_mul, mul_comm _ 2, two_mul] using ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
