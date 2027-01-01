module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Linear

/-! Dominate the signed Taylor tail by the positive Laplace transform at unit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


theorem Positive.expansion (h : Positive ν X) (ha : Local a) (r : ℝ) :
    HasSum (fun n => r^n * Pressure.term ν X (field a) n)
      (pairing ν X (tilt (r • a))) := by
  refine (Pressure.real_expansion ν (IsBoundedObservable.of_continuous h.1)
    (ha.smul r).continuous).congr_fun fun n => ?_
  simp only [Pressure.term,pairing,field_smul,mul_pow,mul_left_comm (X _) (r^n),
    integral_const_mul,mul_div_assoc]

theorem Positive.one_le (h : Positive ν X) (ha : Local a) (he : 0 ≤ a) :
    pairing ν X (field a) ≤ pairing ν X (tilt a) := by
  have hs := Pressure.real_expansion ν (IsBoundedObservable.of_continuous h.1) ha.continuous
  have hi := hs.summable.le_tsum 1 fun n _ => h.coeff ha he n
  rw [hs.tsum_eq] at hi
  simpa only [Pressure.term,Nat.factorial_one,Nat.cast_one,div_one,pow_one] using! hi

theorem Positive.remainder (h : Positive ν X) (ha : Local a) (he : 0 ≤ a)
    {r : ℝ} (hr : |r| ≤ 1) :
    |pairing ν X (tilt (r • a)) - ((∫ σ, X σ ∂ν.toMeasure) + r * pairing ν X (field a))| ≤
      r^2 * pairing ν X (tilt a) := by
  have hs := (hasSum_nat_add_iff' 2).mpr (h.expansion ha r)
  have ht := (hasSum_nat_add_iff' 2).mpr
    (Pressure.real_expansion ν (IsBoundedObservable.of_continuous h.1) ha.continuous)
  have hu := hs.norm_le_of_bounded (ht.mul_left (r^2)) fun n => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.coeff ha he _),abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (h.coeff ha he _)
    rw [pow_add,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg r) (pow_le_one₀ (abs_nonneg _) hr)
  have ho := Finset.sum_nonneg
    (s := Finset.range 2) (fun n _ => h.coeff ha he n)
  have hv := hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ho) (sq_nonneg _))
  simpa only [Real.norm_eq_abs,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    pow_zero,pow_one,one_mul,Pressure.term,pairing,tilt,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,mul_one] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
