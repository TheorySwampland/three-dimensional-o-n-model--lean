module

public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Asymptotic
import Mathlib.Tactic

/-! Ratios of normalizing constants at comparable scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {t s : α → ℝ} {z : ℝ}

theorem ratio (N : ℕ+) (ht : Tendsto t l atTop) (hs : Tendsto s l (𝓝 z)) (hz : 0 < z) :
    Tendsto (fun i => b N (t i * s i) / b N (t i)) l (𝓝 (1 / z ^ Shape.d N)) := by
  have ht' := (asymptotic N).comp (ht.atTop_mul_pos hz hs)
  have hr := ht'.div ((asymptotic N).comp ht) (Shape.cN_pos N).ne'
  have hp := hs.rpow_const (p := Shape.d N) (.inl hz.ne')
  have h := hr.div hp (Real.rpow_pos_of_pos hz _).ne'
  rw [div_self (Shape.cN_pos N).ne'] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hs.eventually (lt_mem_nhds hz)]
    with i hti hsi
  change ((t i * s i) ^ Shape.d N * b N (t i * s i) /
    (t i ^ Shape.d N * b N (t i))) / s i ^ Shape.d N = _
  rw [Real.mul_rpow hti.le hsi.le]
  have h₁ := Real.rpow_pos_of_pos hti (Shape.d N)
  have h₂ := Real.rpow_pos_of_pos hsi (Shape.d N)
  have h₃ := b_pos N (t i)
  field_simp

theorem ratio_two (N : ℕ+) (ht : Tendsto t l atTop) (hs : Tendsto s l (𝓝 2)) :
    Tendsto (fun i => b N (t i * s i) / b N (2 * t i)) l (𝓝 1) := by
  have h := ratio N (ht.const_mul_atTop zero_lt_two) (hs.div_const 2) (by norm_num)
  rw [div_self (by norm_num : (2:ℝ) ≠ 0),Real.one_rpow,div_one] at h
  refine h.congr fun i => ?_
  rw [show 2 * t i * (s i / 2) = t i * s i by ring]

variable {ρ : ℝ} {r : ℕ} {L : α → ℕ+}

theorem kappa_pos (hρ : 0 < ρ) (hr : 0 < r) (L : ℕ+) : 0 < kappa ρ r L := by
  have := Shape.width_pos L
  unfold kappa
  positivity

theorem kappa_limit (hρ : 0 < ρ) (hr : 0 < r) (hL : Tendsto L l atTop) :
    Tendsto (fun i => kappa ρ r (L i)) l atTop :=
  ((Chart.width_limit.comp hL).const_mul_atTop (mul_pos zero_lt_two hρ)).atTop_div_const
    (Nat.cast_pos.mpr hr)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
