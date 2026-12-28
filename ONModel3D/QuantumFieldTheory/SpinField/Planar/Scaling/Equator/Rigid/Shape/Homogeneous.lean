module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape.Profile

/-! Transport the radial character to every separated moment by
evaluating the same physical sites in the two units of the orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape

open Critical Critical.Interaction Collision NonGaussian QFTInfra.Foundation
open Orbit (gain gain_pos act act_mem timeAct)
open Selection.Speed (spacing_neg_log)
open Thermal.Crossing (Homogeneous)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2} {d : ℝ}

private theorem unscale {n : ℕ} (hu : 0 < line P 1) (l : Fin n → Fin 2) (x : Config 2 n) :
    Magnetic.kernel P n l x = Real.sqrt (line P 1) ^ n * normalizedKernel P n l x := by
  erw [normalizedKernel, inv_pow, mul_inv_cancel_left₀
    (pow_ne_zero n (Real.sqrt_pos.mpr hu).ne')]

variable (h : Shape ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p)
    (hu : 0 < line P 1) (hd : ∀ x : ℝ, 0 < x → line P x / line P 1 = x ^ (-2*d))

include hν hS hp hP hu hd

private theorem factor (r : Spacing) :
    gain p r P * Real.sqrt (line (act p r P) 1) = r.val ^ d * Real.sqrt (line P 1) := by
  have hv := moved hν hS hp hP hu (-Real.log r.val)
  rw [timeAct, spacing_neg_log] at hv
  have he := line_timeAct hν hS hp hP (-Real.log r.val) one_pos
  rw [timeAct, spacing_neg_log, mul_one, Real.exp_neg, Real.exp_log r.property] at he
  have ht := (div_eq_iff hu.ne').mp (hd _ (inv_pos.mpr r.property))
  apply (sq_eq_sq₀ (mul_nonneg (gain_pos hp (cluster_unit hν hS hp hP).1 r).le
    (Real.sqrt_nonneg _)) (mul_nonneg (Real.rpow_nonneg r.property.le _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, ← he, ht,
    Real.inv_rpow r.property.le, neg_mul, Real.rpow_neg r.property.le, inv_inv,
    ← Real.rpow_mul_natCast r.property.le]
  push_cast
  rw [mul_comm (2 : ℝ) d]

include h

theorem homogeneous : Homogeneous P d := by
  intro n l x hx r
  have hv := moved hν hS hp hP hu (-Real.log r.val)
  rw [timeAct, spacing_neg_log] at hv
  have hj : Function.Injective (r.val • x) :=
    fun _ _ e => hx (smul_right_injective _ r.property.ne' e)
  have hc := h P hP hu _ (act_mem hν hS hp hP r) hv n l _ hj
  have he : Magnetic.kernel P n l x = (r.val ^ d) ^ n * Magnetic.kernel P n l (r.val • x) := by
    calc
      _ = gain p r P ^ n * Magnetic.kernel (act p r P) n l (r.val • x) :=
        Magnetic.kernel_act hν hS hp hP r l hx
      _ = _ := by
        rw [unscale hv, ← hc, ← mul_assoc, ← mul_pow, factor hν hS hp hP hu hd, mul_pow,
          mul_assoc, ← unscale hu]
  rw [he, ← Real.rpow_mul_natCast r.property.le, neg_mul, mul_comm _ d, Real.rpow_neg r.property.le,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos r.property _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape
