module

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
open Lower (ref short ref_sum)
open Pole (tip inward)
open Leg (leg)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {q : Cycle}
  (h : Selected ν S z μ Δ q)
include h

theorem ref_close {c M : ℝ} (he : ∀ᶠ x in inward, |leg q.main ν z Δ tip x - c| < M) :
    ∀ᶠ p in q.phase, |ref ν z p.2 (short Δ p.1 p.2) - c| ≤ M := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.radial_pos,zone_small q (Δ := Δ) ((Pole.inward_coord zero_lt_one).and he)]
    with r hr hall
  refine short_sub_le q.main hr (ref_sum ν z) ?_
  intro x hx i hi
  obtain ⟨⟨hx₀,hx₁⟩,hb⟩ := hall x hx
  have ht := ref_atom h.toSample hi hx₀ hx₁
  exact ((ht.sub_const c).abs.eventually_lt_const hb).mono fun _ ha => ha.le

private theorem ref_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in q.phase, -δ ≤ ref ν z p.2 (short Δ p.1 p.2) ∧
      ref ν z p.2 (short Δ p.1 p.2) ≤ 2 + δ := by
  have ht : ∀ᶠ x in inward, |leg q.main ν z Δ tip x - 1| < 1 + δ := by
    refine Eventually.filter_mono Pole.inward_le ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hb := Leg.leg_bound h.toSample (Pole.unit_tip Δ) (show x ≠ 0 from hx)
    rw [abs_lt]
    constructor <;> linarith only [hb.1,hb.2,hδ]
  filter_upwards [ref_close h ht] with p hp
  rw [abs_le] at hp
  constructor <;> linarith only [hp.1,hp.2]

theorem ref_limit :
    Tendsto (fun p => ref ν z p.2 (short Δ p.1 p.2)) q.phase (𝓝 (q.slope ν z Δ)) :=
  (q.phase_bounded (ref_range h zero_lt_one)).1

theorem slope_nonneg : 0 ≤ q.slope ν z Δ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have he : -δ ≤ q.slope ν z Δ := (q.phase_bounded (ref_range h hδ)).2.1
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
