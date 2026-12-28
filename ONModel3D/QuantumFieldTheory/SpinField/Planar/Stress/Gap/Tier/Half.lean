module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Hankel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice

/-! # A nonzero half-integral-spin space has at least one residual degree -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q : ℝ} {g : Space → ℝ} {c : Part}

/-- The norm at height one is bounded by the geometric mean of the
norms at the boundary and at height two. -/
theorem Slice.odd_degree (h : Slice q a g) (hg : 0 < g a)
    (ho : ∀ x, g (-x) = -g x) : 1 ≤ q := by
  by_contra! hq
  obtain ⟨u⟩ := chart_exists h.unit
  obtain ⟨R,hR,hR'⟩ := ((u.row_pos h.toGrowth hg).and (eventually_gt_atTop (0 : ℝ))).exists
  let P (t : ℝ) := probe (R^2) (u.row g t)
  have hr := sq_pos_of_pos hR'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h₀ : Tendsto (fun t => P (t+t)) (𝓝[>] 0) (𝓝 (P 0)) := by
    exact (u.cont_zero h.toGrowth hr hq).tendsto.comp (by simpa using ht.add ht)
  have h₁ : Tendsto (fun t => P (t+1)) (𝓝[>] 0) (𝓝 (P 1)) := by
    exact (u.probe_cont h.toGrowth hr).tendsto.comp (by simpa using ht.add_const 1)
  have hh : P 1 ^ 2 ≤ P 0 * P (1+1) := by
    apply le_of_tendsto_of_tendsto (h₁.pow 2) (h₀.mul_const (P (1+1)))
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact u.pair_sq h hr hp one_pos
  have he : P 0 = 0 := u.probe_zero h ho
  rw [he, zero_mul] at hh
  exact (sq_pos_of_pos hR).not_ge hh

theorem Target.half_integral {m : ℕ} (h : Target c m q) (hm : (-1 : ℝ)^m = -1) :
    1 ≤ q := by
  obtain ⟨W,_,_,p,A,hA⟩ := h
  exact (p.odd_slice hm (.coord 0) A).odd_degree
    (p.odd_pos hm hA.ne 0) (p.odd_parity _ _)

theorem Target.half (h : Target c 3 q) : 1 ≤ q :=
  h.half_integral (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
