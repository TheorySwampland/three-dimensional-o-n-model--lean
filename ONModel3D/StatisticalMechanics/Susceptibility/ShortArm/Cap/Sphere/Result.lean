module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
import Mathlib.Tactic

/-! An ambient ball in the solid sector gives a polynomial lower
bound on the normalized spherical cap. All poles share the same
constant, including for the two-point sphere in dimension one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Sphere

open Filter MeasureTheory Metric
open PhaseDiagram.Length (pole norm_pole)

variable {N : ℕ+} {ε : ℝ}

theorem ball_lower (x : Spin N) (hε : 0 < ε) (he : ε ≤ 2) :
    (ε / 4)^N.val ≤ (sphereLaw N).real (ball x ε) := by
  let μ := (volume : Measure (SpinSpace N))
  have hn : Module.finrank ℝ (SpinSpace N) = N.val := by
    simp only [SpinSpace, finrank_euclideanSpace, Fintype.card_fin]
  have hpos : 0 < μ.toSphere.real Set.univ := by
    let _ : Nonempty (Fin N) := ⟨⟨0,N.pos⟩⟩
    exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp
      (Measure.toSphere_ne_zero μ)) (measure_ne_top _ _)
  have hb := μ.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball hε x
  rw [hn, Measure.toSphereBallBound, ite_eq_left ⟨N.pos.ne', hε⟩] at hb
  have hm : ε.toNNReal ≤ 2 := by exact_mod_cast (show (ε.toNNReal:ℝ) ≤ 2 by simpa [hε.le])
  rw [min_eq_left hm] at hb
  push_cast at hb
  rw [Real.coe_toNNReal _ hε.le] at hb
  rw [measureReal_def, sphereLaw, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div]
  change _ ≤ μ.toSphere.real (ball x ε) / μ.toSphere.real Set.univ
  rw [le_div_iff₀ hpos, Measure.toSphere_real_apply_univ, hn]
  exact le_trans (le_of_eq (by ring)) hb

theorem cap (j : Fin N) (hε : 0 < ε) (he : ε ≤ 2) :
    (ε / 4)^N.val ≤ (sphereLaw N).real {s : Spin N | ‖s.val - pole j‖ ≤ ε} := by
  let x : Spin N := ⟨pole j, mem_sphere_zero_iff_norm.mpr (norm_pole j)⟩
  refine (ball_lower x hε he).trans (measureReal_mono fun s hs => ?_)
  change dist s.val (pole j) < ε at hs
  rw [dist_eq_norm_sub] at hs
  exact hs.le

theorem lower (N : ℕ+) (k : ℕ) :
    ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j : Fin N,
      1 / (n:ℝ)^D ≤ (sphereLaw N).real {s : Spin N | ‖s.val - pole j‖ ≤ 1 / (n:ℝ)^k} := by
  refine ⟨(k+1) * N.val, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn j
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (1:ℝ) ≤ n := by linarith
  have hh : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have ht := one_le_pow₀ (n := k) hn'
  refine le_trans ?_ (cap j (by positivity) ((one_div_le_one_div_of_le one_pos ht).trans
    (by norm_num)))
  rw [pow_mul, ← one_pow N.val (M := ℝ), ← div_pow, pow_succ]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_pow, div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cap.Sphere
