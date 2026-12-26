module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Series.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! Holding the second index fixed leaves an entire function of the
first variable. The same factorial estimate controls varying coefficients
on compact sets. Only the first two rows survive in a thin pencil. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Filter
open scoped Topology

variable {c : Data} {C : ℝ}

private theorem row_le (h : Bound c C) (hC : 0 ≤ C) (k : ℕ) {w : ℂ} {r : ℝ}
    (hw : ‖w‖ ≤ r) (j : ℕ) :
    ‖c j k * w^j‖ ≤ (C*r)^j / j.factorial * (C^k / k.factorial) := by
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (h j k) (pow_le_pow_left₀ (norm_nonneg w) hw j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem Bound.row_hasSum (h : Bound c C) (hC : 0 ≤ C) (k : ℕ) (w : ℂ) :
    HasSum (fun j => c j k * w^j) (row c k w) :=
  (((Real.summable_pow_div_factorial (C*‖w‖)).mul_right (C^k / k.factorial)).of_norm_bounded
    (row_le h hC k le_rfl)).hasSum

theorem Bound.row_entire (h : Bound c C) (hC : 0 ≤ C) (k : ℕ) :
    Differentiable ℂ (row c k) := by
  intro w
  have hs := (Real.summable_pow_div_factorial (C*(‖w‖ + 1))).mul_right (C^k / k.factorial)
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun j u => c j k * u^j) hs (fun _ => by fun_prop)
    Metric.isOpen_ball (fun j u hu => row_le h hC k (norm_lt_of_mem_ball hu).le j)).differentiableAt
      (Metric.ball_mem_nhds w zero_lt_one)

theorem Thin.value_eq (ht : Thin c) (h : Bound c C) (hC : 0 ≤ C) :
    value c = Branch.affine (row c 0) (row c 1) := by
  funext p
  rw [value, (h.summable hC p).tsum_prod, Branch.affine,
    ← ((h.row_hasSum hC 0 p.1).add ((h.row_hasSum hC 1 p.1).mul_left p.2)).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => ?_)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      term, pow_zero, mul_one, pow_one]
    ring
  · simp only [term, ht j k (le_of_not_gt (mt Finset.mem_range.mpr hk)), zero_mul]

theorem row_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {a : ι → Data} {c : Data}
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ i in L, Bound (a i) C)
    (ht : ∀ j k, Tendsto (fun i => a i j k) L (𝓝 (c j k))) (k : ℕ) :
    TendstoLocallyUniformly (fun i => row (a i) k) (row c k) L := by
  have hc : Bound c C := fun j l => le_of_tendsto (ht j l).norm (hb.mono fun i hi => hi j l)
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun w => ?_
  have hw : Tendsto (fun p : ι × ℂ => p.2) (L ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have hs := (Real.summable_pow_div_factorial (C*(‖w‖ + 1))).mul_right (C^k / k.factorial)
  have hu : Tendsto (fun p : ι × ℂ => row (a p.1) k p.2) (L ×ˢ 𝓝 w) (𝓝 (row c k w)) := by
    unfold row
    refine tendsto_tsum_of_dominated_convergence hs
      (fun j => ((ht j k).comp tendsto_fst).mul (hw.pow j)) ?_
    filter_upwards [tendsto_fst.eventually hb, hw.norm.eventually_le_const (lt_add_one _)]
      with p hp hq
    exact row_le hp hC k hq
  exact ((((hc.row_entire hC k).continuous.tendsto w).comp hw).prodMk_nhds hu).mono_right
    (nhds_le_uniformity _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
