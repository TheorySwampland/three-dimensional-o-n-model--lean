module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Push

/-!
# Support and moment bounds uniform over prescribed degrees
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Mesh.Grid (centered)
open Displacement.Posterior (Local normMoment)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {a b l : ℕ}

theorem fee_le (ha : a ≤ n) (m : ℕ) : fee a m ≤ fee n m := by
  have hl := Nat.mul_le_mul_right m ha
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hl))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 27) hl) (by positivity) (by positivity)

theorem signal_center_moment (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (i : Fin 2) (ha : a ≤ n) :
    normMoment r 12 (centered ν (signal ν r i a)) ≤
      2^12 * (fee n 12 + (fee n 1)^12) := by
  let μ := (freeCube r).toMeasure
  let X := signal ν r i a
  let y := mean ν r i a
  have hi : Integrable (fun ω => |X ω|^12) μ := (signal_local ..).int_pow _ _
  have ht := integrable_const (μ := μ) (|y|^12)
  have hy : |y|^12 ≤ (fee n 1)^12 :=
    pow_le_pow_left₀ (abs_nonneg _) ((mean_bound hν hr i a).trans (fee_le ha _)) _
  have hh : Integrable (fun ω => |X ω - y|^12) μ :=
    (bounded_pow (.of_continuous ((signal_continuous ..).sub continuous_const)) 12).integrable _
  refine (integral_mono hh ((hi.add ht).const_mul ((2:ℝ)^12)) (fun _ => subtract_bound _ _ _)).trans ?_
  rw [integral_const_mul, integral_add' hi ht, integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((signal_free hν hr i a 12).trans (fee_le ha _)) hy) (by positivity)

theorem side_power (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ) (i : Fin 2) :
    (side ν r l i)^(2*a) = shift (top i (offset l)) (signal ν r i a) := rfl

theorem side_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ) (i : Fin 2) :
    Continuous ((side ν r l i)^(2*a)) :=
  (signal_continuous ν r i a).comp (StatisticalMechanics.continuous_shift (top i (offset l)))

theorem side_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ) (i : Fin 2) :
    Local (r+l) ((side ν r l i)^(2*a)) :=
  (signal_local ν r i a).translate ((top_mem i).mpr (offset_mem l))

theorem pair_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Continuous (pair ν r l (2*a) (2*b)) :=
  (side_continuous ν r l a 0).mul (side_continuous ν r l b 1)

theorem pair_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Local (r+l) (pair ν r l (2*a) (2*b)) :=
  (side_local ν r l a 0).mul (side_local ν r l b 1)

theorem side_moment (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (l : ℕ) (i : Fin 2) (ha : a ≤ n) (m : ℕ) :
    (∫ ω, |((side ν r l i)^(2*a)) ω|^m ∂ν.toMeasure) ≤ fee n m := by
  rw [side_power]
  have he := shift_mean hν (bounded_pow (signal_local ν r i a).bounded m).1 (top i (offset l))
  exact he.trans_le ((signal_moment hν hr i a m).trans (fee_le ha m))

theorem pair_moment (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (l : ℕ) (ha : a ≤ n) (hb : b ≤ n) (m : ℕ) :
    (∫ ω, |pair ν r l (2*a) (2*b) ω|^m ∂ν.toMeasure) ≤ 2 * fee n (2*m) := by
  have h₁ := (bounded_pow (side_local ν r l a 0).bounded (2*m)).integrable ν
  have h₂ := (bounded_pow (side_local ν r l b 1).bounded (2*m)).integrable ν
  have h₃ := (bounded_pow (pair_local ν r l a b).bounded m).integrable ν
  refine (integral_mono h₃ (h₁.add h₂) ?_).trans ?_
  · intro ω
    have he (x y : ℝ) : |x*y|^m ≤ |x|^(2*m) + |y|^(2*m) := by
      rw [abs_mul, mul_pow, mul_comm 2 m, pow_mul, pow_mul]
      nlinarith only [sq_nonneg (|x|^m - |y|^m), sq_nonneg (|x|^m), sq_nonneg (|y|^m)]
    exact he _ _
  · rw [integral_add' h₁ h₂, two_mul (fee n (2*m))]
    exact add_le_add (side_moment hν hr l 0 ha _) (side_moment hν hr l 1 hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
