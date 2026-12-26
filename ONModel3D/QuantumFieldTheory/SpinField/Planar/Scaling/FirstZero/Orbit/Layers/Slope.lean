module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! The elementary range from zero to two suffices for existence of
the reference limit on the returning radii. A strict improvement of
the upper endpoint can be made separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Lower (ref short shortAt ref_sum)
open Pole (tip inward)
open Leg (leg legAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ : ℝ} {Γ : Ring.Gauge} {q : Cycle}

section

variable (h : SelectedAt ν S z μ Γ q)
include h

theorem ref_close_at {K : ℝ} (hc : Covers q Γ K) {c M : ℝ}
    (he : ∀ᶠ x in inward ⊓ Leg.approach Γ K, |legAt q.main ν z Γ tip x - c| < M) :
    ∀ᶠ p in q.phase, |ref ν z p.2 (shortAt Γ p.1 p.2) - c| ≤ M := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.radial_pos,zone_small_at hc
    (((Pole.inward_coord zero_lt_one).filter_mono inf_le_left).and he)]
    with r hr hall
  refine short_sub_le_at q.main (Γ := Γ) hr (ref_sum ν z) ?_
  intro x hx i hi
  obtain ⟨⟨hx₀,hx₁⟩,hb⟩ := hall x hx
  have ht := ref_atom_at h.toSampleAt hi hx₀ hx₁
  exact ((ht.sub_const c).abs.eventually_lt_const hb).mono fun _ ha => ha.le

private theorem ref_range_at {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in q.phase, -δ ≤ ref ν z p.2 (shortAt Γ p.1 p.2) ∧
      ref ν z p.2 (shortAt Γ p.1 p.2) ≤ 2 + δ := by
  obtain ⟨K,_,hc⟩ := covers h
  have ht : ∀ᶠ x in inward ⊓ Leg.approach Γ K, |legAt q.main ν z Γ tip x - 1| < 1 + δ := by
    refine Eventually.filter_mono (inf_le_left.trans Pole.inward_le) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hb := Leg.leg_bound_at h.toSampleAt (Leg.unit_tip_at h.toSampleAt) (show x ≠ 0 from hx)
    rw [abs_lt]
    constructor <;> linarith only [hb.1,hb.2,hδ]
  filter_upwards [ref_close_at h hc ht] with p hp
  rw [abs_le] at hp
  constructor <;> linarith only [hp.1,hp.2]

theorem ref_limit_at :
    Tendsto (fun p => ref ν z p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 (q.slopeAt ν z Γ)) :=
  (q.phase_bounded (ref_range_at h zero_lt_one)).1

theorem slope_nonneg_at : 0 ≤ q.slopeAt ν z Γ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have he : -δ ≤ q.slopeAt ν z Γ := (q.phase_bounded (ref_range_at h hδ)).2.1
  linarith only [he]

end

theorem slope_power (q : Cycle) (ν : State) (z : UnitFn) (Δ : ℝ) :
    q.slopeAt ν z (Ring.homogeneous Δ) = q.slope ν z Δ := by
  simp only [Cycle.slopeAt, Cycle.slope, show shortAt (Ring.homogeneous Δ) = short Δ from rfl]

variable (h : Selected ν S z μ Δ q)
include h

theorem ref_close {c M : ℝ} (he : ∀ᶠ x in inward, |leg q.main ν z Δ tip x - c| < M) :
    ∀ᶠ p in q.phase, |ref ν z p.2 (short Δ p.1 p.2) - c| ≤ M :=
  ref_close_at h.general (covers_power q h.toRegular) (he.filter_mono inf_le_left)

theorem ref_limit :
    Tendsto (fun p => ref ν z p.2 (short Δ p.1 p.2)) q.phase (𝓝 (q.slope ν z Δ)) := by
  simpa only [slope_power, show shortAt (Ring.homogeneous Δ) = short Δ from rfl] using
    ref_limit_at h.general

theorem slope_nonneg : 0 ≤ q.slope ν z Δ := by
  rw [← slope_power]
  exact slope_nonneg_at h.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
