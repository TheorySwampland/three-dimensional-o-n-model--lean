module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Density
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Averaging the magnetic price over a random ordering leaves a
harmonic sum. Include the factor for the remaining block count and
the integrated Gaussian precision in the same loss estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset NonGaussian Threshold

variable {ν : State} {α C N : ℝ} {r R J f n : ℕ}

/-- After the average over locations and the derivative integral. -/
def factor (ν : State) (R r : ℕ) (N α : ℝ) (J f : ℕ) :=
  N^(d α (D ν r N)) / (R:ℝ)^3 * moment ν r N α (step J) f *
    (boxSum ν R / precision α ν R r)

theorem Resolution.factor_bound (t : Resolution ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N) :
    factor ν R r N α J f ≤ J * C * N^(-(2*epsilon α)/3) := by
  have hR := outer_pos t.inner he t.large.le
  have hR' := (Nat.cast_pos.mpr hR : 0 < (R:ℝ))
  have ha := axial_pos t.growth.free R
  have hp := precision_pos t.growth.free α t.inner hR
  have hb := boxSum_pos t.growth.free R
  have hn := t.pos
  have hu := mul_le_mul_of_nonneg_left (t.moment_outer s he)
    (by positivity : 0 ≤ N^(d α (D ν r N)) / (R:ℝ)^3)
  have hv := div_le_div_of_nonneg_right (t.growth.volume hR).2 hp.le
  refine (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq ?_
  have hq := precision_eq t.growth.free α t.inner (t.large.trans_eq he.symm)
  rw [he] at hq
  rw [hq]
  calc
    _ = J * C * (N^(d α (D ν r N)) * N^(-Q ν r N 1 + epsilon α / 3) /
          N^(m α (Q ν r N) (D ν r N))) := by field_simp
    _ = _ := by
      rw [← Real.rpow_add hn,← Real.rpow_sub hn,m]
      ring_nf

theorem harmonic_bound (ha : 0 < α) (hn : 1 ≤ N) (hm : (n:ℝ) ≤ N^3) :
    ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ ≤ (1 + 18/epsilon α) * N^(epsilon α/6) := by
  have he := epsilon_pos ha
  have hp := zero_lt_one.trans_le hn
  by_cases hz : n = 0
  · rw [hz,show Icc 1 (0:ℕ) = ∅ by simp,sum_empty]
    positivity
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hw := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hm
  rw [Real.log_pow,Nat.cast_ofNat] at hw
  have hl := Real.log_le_rpow_div hp.le (by positivity : 0 < epsilon α/6)
  have hs := Real.one_le_rpow hn (by positivity : 0 ≤ epsilon α/6)
  refine h.trans ((add_le_add le_rfl hw).trans ?_)
  rw [add_mul,one_mul]
  refine add_le_add hs ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_)
  field_simp
  norm_num

theorem Resolution.permutation (t : Resolution ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N)
    (hm : (n:ℝ) ≤ N^3) :
    (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ * factor ν R r N α J f) ≤
      (1 + 18/epsilon α) * J * C * N^(-epsilon α/2) := by
  rw [← sum_mul]
  have hn := t.pos
  have hC := t.growth.constant_pos
  refine (mul_le_mul_of_nonneg_left (t.factor_bound s he)
    (sum_nonneg fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i))).trans ?_
  refine (mul_le_mul_of_nonneg_right (harmonic_bound t.growth.pos t.large.le hm)
    (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hn]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
