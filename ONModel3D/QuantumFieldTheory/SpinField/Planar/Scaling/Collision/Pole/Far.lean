module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Triangular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Compare

/-! The remote normalization is kept before taking the inner limit.
We first compare the folded exterior, then remove the lower charges
by triangular induction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem remote_compare (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      sum Δ (fun j => far ν z Δ j a.1 a.2) (fun j => Pole.pure ν z Δ j a.2) k -
        total Δ b k * leg ν z Δ tip a.1) outside (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := max 1 |total Δ b k|
  obtain ⟨t,ht,hT⟩ := (unit_tip Δ).compare h hg hu hc
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by omega : 4 ≤ k+4)
    (le_max_left 1 _ : 1 ≤ M) (half_pos hε)
  obtain ⟨ρ,hρ,hr⟩ := hT 1 zero_lt_one
  have hv : ∀ᶠ v : Point 2 in 𝓝[≠] 0, 0 < ‖v‖ ∧ ‖v‖ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)]
      with v hv hv'
    exact ⟨norm_pos_iff.mpr hv,(dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le⟩
  filter_upwards [outside_fst.eventually hv,
    outside_snd.eventually (far_source h hg hc k (le_max_right ..) ht),
    outside_snd.eventually (eventually_ge_atTop (2:ℝ))] with a h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,← far_packet h.toRegular hg _ _ (by linarith only [h₃])]
  exact (hr (far_admits k le_rfl h₃) h₂ h₁.1 h₁.2).trans_lt (half_lt_self hε)

theorem far_compare (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (k : ℕ) :
    Tendsto (fun a : Point 2 × ℝ =>
      far ν z Δ k a.1 a.2 - b (k+1) * leg ν z Δ tip a.1) outside (𝓝 0) := by
  obtain ⟨A,_,hA,ha⟩ := leg_bound h hg hu
  refine triangular (L := outside) (Δ := Δ) (a := fun x j => far ν z Δ j x.1 x.2)
    (c := fun x j => Pole.pure ν z Δ j x.2) (g := fun x => leg ν z Δ tip x.1)
    hc.zero (fun j => (tendsto_pure h hg hc j).comp outside_snd) ?_
    (remote_compare h hg hu hc) k
  refine outside_fst.eventually (p := fun v => |leg ν z Δ tip v| ≤ 2) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : Point 2) (by norm_num : (0:ℝ) < 1/16))] with v hv hv'
  obtain ⟨h₀,h₁⟩ := ha (unit_tip Δ) (norm_pos_iff.mpr hv)
    ((dist_zero_right v).symm.trans_le (Metric.mem_ball.mp hv').le)
  rw [abs_of_nonneg h₀]
  exact h₁.trans hA.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
