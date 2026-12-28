module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Local

/-! # Smoothness across cell boundaries

Locally the lattice sum has one fixed finite indexing set. In particular
the measurable choice of a nearest cell does not enter any derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

open Critical (mem_box_norm)
open Filter
open scoped Topology ContDiff

theorem neighborhood (b : Table) (x : Point 2) :
    ∃ S : Finset Site, ∀ᶠ y in 𝓝 x,
      value b y = 1 + amplitude * ∑ j ∈ S, (b j).val * window (y - embed j) := by
  let S := box ⌈‖x‖ + 5⌉₊
  refine ⟨S,?_⟩
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [value_eq_sum,tsum_eq_sum (s := S)]
  intro j hj
  refine mul_eq_zero_of_right _ ?_
  by_contra hw
  apply hj
  apply mem_box_norm.mpr
  have hu := active_lt (mem_active.mpr hw)
  have hd := norm_sub_le y (y - embed j)
  rw [sub_sub_cancel,embed_norm] at hd
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact (show ‖j‖ ≤ ‖x‖ + 5 by
    have h := norm_sub_le x (x-y)
    rw [sub_sub_cancel,norm_sub_rev x y] at h
    linarith only [hu,hd,hy,h]).trans (Nat.le_ceil _)

theorem smooth_value (b : Table) : ContDiff ℝ ∞ (value b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨S,hS⟩ := neighborhood b x
  have h : ContDiff ℝ ∞ (fun y : Point 2 =>
      1 + amplitude * ∑ j ∈ S, (b j).val * window (y - embed j)) := by
    have hw := smooth_window
    fun_prop
  exact h.contDiffAt.congr_of_eventuallyEq hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
