module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! The slope is nonnegative and is read along the selected inner shells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open Collision.Lower (ref shortAt ref_sum)
open Pole (tip inward)
open Leg (legAt)
open FirstZero.Orbit (Cycle)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Γ : Ring.Gauge} {q : Cycle}

section

variable (h : SelectedAt ν S z μ Γ q)
include h

theorem ref_close_at {K : ℝ} (hc : Covers q Γ K) {c M : ℝ}
    (he : ∀ᶠ x in inward ⊓ Leg.approach Γ K, |legAt q.main ν z Γ tip x - c| < M) :
    ∀ᶠ p in q.phase, |ref (ν p.2.2) z p.2 (shortAt Γ p.1 p.2) - c| ≤ M := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.radial_pos,zone_small_at hc
    (((Pole.inward_coord zero_lt_one).filter_mono inf_le_left).and he)]
    with r hr hall
  refine short_sub_le_at q.main (Γ := Γ) (F := fun a => ref (ν a.2) z a)
    hr (fun a => ref_sum (ν a.2) z a) ?_
  intro x hx i hi
  obtain ⟨⟨hx₀,hx₁⟩,hb⟩ := hall x hx
  have ht := ref_atom_at h.toSampleAt hi hx₀ hx₁
  exact ((ht.sub_const c).abs.eventually_lt_const hb).mono fun _ ha => ha.le

private theorem ref_range_at {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in q.phase, -δ ≤ ref (ν p.2.2) z p.2 (shortAt Γ p.1 p.2) ∧
      ref (ν p.2.2) z p.2 (shortAt Γ p.1 p.2) ≤ 2 + δ := by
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
    Tendsto (fun p => ref (ν p.2.2) z p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 (slopeAt q ν z Γ)) :=
  (q.phase_bounded (ref_range_at h zero_lt_one)).1

theorem slope_nonneg_at : 0 ≤ slopeAt q ν z Γ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have he : -δ ≤ slopeAt q ν z Γ := (q.phase_bounded (ref_range_at h hδ)).2.1
  linarith only [he]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
