module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Asymptotics Filter
open Meet.Weight (actual)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {l : Filter ℕ} {w D : ℕ → ℝ}

private theorem actual_positive (hw : Meet.PositiveScale l w) (hc : Common l w D) :
    ∀ᶠ n in l, (1 : ℝ) ≤ actual w D n := by
  obtain ⟨h₁, h₂, _⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [hw.large, (h₁.trans h₂).bound one_pos] with n hn hb
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs] at hb
  exact hn.trans ((le_abs_self _).trans hb)

/-- The rounded block widths at every depth of a real restart stay within
the time interval supported by the common depth. -/
theorem round_time (hw : Meet.PositiveScale l w) (hc : Common l w D)
    {m : ℕ} (hm : 0 < m) (L : ℕ) (C : ℝ) :
    let ℓ := Real.log (width m)
    let T := Speed.time (Real.log (width L)) ℓ
    ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)), let y := Real.exp (x - ℓ*k)
        2 ≤ y ∧ Real.exp (C*k) / y ≤ Real.exp (-(k : ℝ)) ∧
          ∀ i ≤ k, |Real.log (width (radius m (roundedRadius y) i)) - T n| ≤
            ℓ * ((4*k : ℕ) : ℝ) := by
  intro ℓ T
  have hb : (3 : ℝ) ≤ width m := by
    exact_mod_cast (show 3 ≤ width m by unfold width; omega)
  have hℓ : 1 ≤ ℓ :=
    (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (width_pos m))).mpr
      (Real.exp_one_lt_three.le.trans hb)
  have hl : 0 ≤ Real.log (width L) :=
    Real.log_nonneg (by exact_mod_cast (width_pos L : 1 ≤ width L))
  filter_upwards [hc.contains hw (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
      (ℓ + |C| + 2), actual_positive hw hc] with n hn hk
  intro k x hx y
  change 1 ≤ (k : ℝ) at hk
  have hA : (ℓ + |C| + 2) * (k : ℝ) < n :=
    hn.trans_le (Nat.cast_le.mpr (reach_le_index _ _))
  have hnT : (n : ℝ) ≤ T n := by
    change (n : ℝ) ≤ Real.log (width L) + ℓ * n
    have hh := mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh, hl]
  have hstart : (|C| + 2) * (k : ℝ) ≤ x - ℓ*k := by
    linarith only [hA, hnT, hx.1]
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hyarg : 1 ≤ x - ℓ*k := by
    linarith only [hstart, hk, mul_nonneg (abs_nonneg C) hk0]
  have hy : 2 ≤ y := by
    change 2 ≤ Real.exp (x - ℓ*k)
    linarith only [hyarg, Real.add_one_le_exp (x - ℓ*k)]
  refine ⟨hy, ?_, ?_⟩
  · change Real.exp (C*k) / Real.exp (x - ℓ*k) ≤ Real.exp (-(k : ℝ))
    rw [← Real.exp_sub, Real.exp_le_exp]
    linarith only [hstart, mul_le_mul_of_nonneg_right (le_abs_self C) hk0, hk0]
  · intro i hi
    let u := Real.log y + ℓ*i
    have hul : u = x - ℓ*k + ℓ*i := by simp only [u, y, Real.log_exp]
    have hku : ℓ ≤ ℓ * (k : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (zero_le_one.trans hℓ)
    have hx' : x ≤ T n + ℓ := by
      rw [← Speed.time_succ]
      exact hx.2
    have hdist : |u - T n| ≤ ℓ * (k : ℝ) := by
      rw [hul]
      have hii := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (zero_le_one.trans hℓ)
      have hip := mul_nonneg (zero_le_one.trans hℓ) (Nat.cast_nonneg (α := ℝ) i)
      exact abs_le.mpr ⟨by linarith only [hx.1, hip], by linarith only [hx', hii, hku]⟩
    have hround : |Real.log (width (radius m (roundedRadius y) i)) - u| ≤ 1 :=
      (round_log hy m i).trans ((div_le_iff₀ (by linarith only [hy])).mpr
        (by simpa only [one_mul] using hy))
    refine (abs_sub_le _ u _).trans ((add_le_add hround hdist).trans ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm ℓ (4 : ℝ), mul_assoc]
    linarith only [hku, hℓ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
