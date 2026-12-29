module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Leading
import Mathlib.Tactic.Ring

/-! The rescaled inner pair costs are fixed, and the crossed costs
stay bounded as the inner configuration approaches the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Filter QFTInfra.Foundation
open Collision (powerKernel)
open scoped Topology

private theorem kernel_scale (Δ : ℝ) {r : ℝ} (hr : 0 < r) (u v : Point 2) :
    r^Δ * r^Δ * powerKernel Δ (r • u) (r • v) = powerKernel Δ u v := by
  have hn : 0 ≤ radius (u-v) := Real.sqrt_nonneg _
  unfold powerKernel
  rw [← smul_sub]
  change r^Δ * r^Δ * radius (r • (u-v))^(-2*Δ) = radius (u-v)^(-2*Δ)
  rw [Stress.Geometry.radius_smul hr.le, Real.mul_rpow hr.le hn, ← mul_assoc,
    ← Real.rpow_add hr, ← Real.rpow_add hr, show Δ+Δ+(-2*Δ) = 0 by ring, Real.rpow_zero, one_mul]

private theorem kernel_swap (Δ : ℝ) (u v : Point 2) :
    powerKernel Δ u v = powerKernel Δ v u := by
  change radius (u-v)^(-2*Δ) = radius (v-u)^(-2*Δ)
  rw [← neg_sub v u, Stress.Geometry.radius_neg]

theorem scale {m n : ℕ} {Δ : ℝ} (_hΔ : 0 < Δ)
    {x : Config 2 n} {y : Config 2 m} (hx : Function.Injective x)
    (hy : Function.Injective (Fin.cons 0 y)) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      Function.Injective (Fin.append y (r • x)) ∧
      (∀ i j, i ≠ j → r^Δ * r^Δ * powerKernel Δ (r • x i) (r • x j) < C) ∧
      (∀ i j, i ≠ j → powerKernel Δ (y i) (y j) < C) ∧
      (∀ i j, powerKernel Δ (r • x i) (y j) < C) ∧
      ∀ i j, powerKernel Δ (y i) (r • x j) < C := by
  let B : ((Fin n × Fin n) ⊕ (Fin m × Fin m)) ⊕ Fin m → ℝ :=
    Sum.elim (Sum.elim (fun z => powerKernel Δ (x z.1) (x z.2))
      (fun z => powerKernel Δ (y z.1) (y z.2))) (fun j => powerKernel Δ 0 (y j))
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  let C := max (0:ℝ) M + 1
  have hC : 0 < C := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  have hb (i) : B i < C :=
    ((hM (Set.mem_range_self i)).trans (le_max_right _ _)).trans_lt (lt_add_of_pos_right _ one_pos)
  have hy₀ (j : Fin m) : y j ≠ 0 := by
    intro h
    apply Fin.succ_ne_zero j
    apply hy
    simpa only [Fin.cons_succ, Fin.cons_zero] using h
  have hcross : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (i : Fin n) (j : Fin m), powerKernel Δ (r • x i) (y j) < C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hrad : Continuous (fun r : ℝ => radius (r • x i - y j)) :=
      Stress.Geometry.continuous_radius.comp ((continuous_id.smul continuous_const).sub continuous_const)
    have hn : radius ((0:ℝ) • x i - y j) ≠ 0 :=
      (Stress.Geometry.radius_pos (by simpa only [zero_smul, zero_sub, neg_ne_zero] using hy₀ j)).ne'
    have hcont : ContinuousAt (fun r : ℝ => powerKernel Δ (r • x i) (y j)) 0 :=
      hrad.continuousAt.rpow_const (.inl hn)
    have hzero : powerKernel Δ ((0:ℝ) • x i) (y j) < C := by
      rw [zero_smul]
      exact hb (.inr j)
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hzero
  refine ⟨C, hC, ?_⟩
  filter_upwards [Stress.Fusion.Odd.distinct_word hx hy, self_mem_nhdsWithin, hcross] with r hi hr hw
  refine ⟨hi, ?_, fun i j _ => hb (.inl (.inr (i,j))), hw, ?_⟩
  · intro i j _
    exact (kernel_scale Δ hr (x i) (x j)).trans_lt (hb (.inl (.inl (i,j))))
  · intro i j
    exact (kernel_swap Δ (y i) (r • x j)).trans_lt (hw j i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
