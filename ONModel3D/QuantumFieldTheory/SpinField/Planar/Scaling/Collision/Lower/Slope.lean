module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest

/-! A strict interval bound on the one-sided leg passes to each short
window after the lattice limit. Shrinking the interval gives the exact
highest-charge value on the same filter of radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Pole (tip inward leg)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}
  (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
  (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)

include h hg hu hc

private theorem ref_close {c M : ℝ} (he : ∀ᶠ x in inward, |leg ν z Δ tip x - c| < M) :
    ∀ᶠ p in phase, |ref ν z p.2 (short Δ p.1 p.2) - c| ≤ M := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [radial_pos, zone_small (Δ := Δ) ((Pole.inward_coord zero_lt_one).and he)]
    with r hr hall
  refine short_sub_le hr (ref_sum ν z) ?_
  intro x hx i hi
  obtain ⟨⟨hx₀,hx₁⟩,hb⟩ := hall x hx
  have ht := ref_atom h hg hu hc hi hx₀ hx₁
  exact (((ht.sub_const c).abs.eventually_lt_const hb).mono fun _ ha => ha.le)

private theorem ref_range :
    Tendsto (fun p => ref ν z p.2 (short Δ p.1 p.2)) phase (𝓝 (slope ν z Δ)) ∧
      0 ≤ slope ν z Δ ∧ slope ν z Δ < 2 := by
  obtain ⟨A, _, hA, ha⟩ := Pole.leg_bound h hg hu
  have hb : ∀ᶠ x in inward, 0 ≤ leg ν z Δ tip x ∧ leg ν z Δ tip x ≤ A := by
    refine Eventually.filter_mono Pole.inward_le ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : Point 2) (by norm_num : (0 : ℝ) < 1/16))] with x hx hs
    exact ha (Pole.unit_tip Δ) (norm_pos_iff.mpr hx)
      ((dist_zero_right x).symm.trans_le (Metric.mem_ball.mp hs).le)
  have he (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ p in phase, -δ ≤ ref ν z p.2 (short Δ p.1 p.2) ∧
        ref ν z p.2 (short Δ p.1 p.2) ≤ A + δ := by
    have ht : ∀ᶠ x in inward, |leg ν z Δ tip x - A/2| < A/2 + δ := by
      filter_upwards [hb] with x hx
      rw [abs_lt]
      constructor <;> linarith only [hx.1, hx.2, hδ]
    filter_upwards [ref_close h hg hu hc ht] with p hp
    rw [abs_le] at hp
    constructor <;> linarith only [hp.1,hp.2]
  have hs (δ : ℝ) (hδ : 0 < δ) : -δ ≤ slope ν z Δ ∧ slope ν z Δ ≤ A + δ :=
    (phase_bounded (he δ hδ)).2
  refine ⟨(phase_bounded (he 1 zero_lt_one)).1, ?_, lt_of_le_of_lt ?_ hA⟩
  · exact le_of_forall_pos_le_add fun δ hδ => by linarith only [(hs δ hδ).1]
  · exact le_of_forall_pos_le_add fun δ hδ => (hs δ hδ).2

theorem ref_limit :
    Tendsto (fun p => ref ν z p.2 (short Δ p.1 p.2)) phase (𝓝 (slope ν z Δ)) :=
  (ref_range h hg hu hc).1

theorem slope_bound : 0 ≤ slope ν z Δ ∧ slope ν z Δ < 2 :=
  (ref_range h hg hu hc).2

theorem slope_highest {d : ℕ} (hd : Terminal.Degree b d) (hk : 2 ≤ d) :
    slope ν z Δ = 2 * (1 - (d : ℝ)⁻¹) := by
  unfold slope
  apply Tendsto.limUnder_eq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := Metric.tendsto_nhds.mp (Pole.highest h hg hu hc hd hk) _ (half_pos hε)
  simp only [Real.dist_eq] at ht ⊢
  exact (ref_close h hg hu hc ht).mono fun _ hp => hp.trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
