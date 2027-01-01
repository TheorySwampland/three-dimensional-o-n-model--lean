module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dominate every moving source by one compact truncation of the
same spherical density. Its partition function converges along the
physical mixed table, so the mass bound needs no radius factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)
open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource cut_one cut_smooth cut_compact)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

def capSource (B L : ℝ) (y : Point 2) := cut L y * (B * Decay.density y)

theorem capSource_applied (hb : 0 < B) (hl : 0 < L) :
    Decay.Applied B (capSource B L) := by
  have he : Continuous (capSource B L) :=
    (cut_smooth L).continuous.mul (continuous_const.mul Decay.smooth)
  have hp : 0 ≤ capSource B L :=
    fun y => mul_nonneg (cut_mem L y).1 (mul_nonneg hb.le (Decay.positive y).le)
  have h₁ (y : Point 2) : |capSource B L y| ≤ B*Decay.density y := by
    rw [abs_of_nonneg (hp y)]
    exact mul_le_of_le_one_left (mul_pos hb (Decay.positive y)).le (cut_mem L y).2
  have h₂ (y : Point 2) (hy : capSource B L y ≠ 0) : y ∈ Metric.closedBall 0 (4*L) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hy (by rw [capSource,cut_zero hl h.le,zero_mul])
  exact ⟨⟨⟨⟨one_pos,le_rfl⟩,hb,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,he.measurable,h₁⟩,
    ⟨_,⟨one_pos,le_rfl⟩,hb,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,h₂,he.measurable,
      fun y => (h₁ y).trans (mul_le_of_le_one_right hb.le (Decay.unit _))⟩⟩,hp⟩

theorem capSource_tracks {l : ℕ → ℝ} (hl : Tendsto l u atTop) (B : ℝ) :
    Cloud.tracks u (fun i => capSource B (l i)) (fun p => B*Decay.density p) := by
  intro p q hq
  refine (((Decay.smooth.tendsto p).comp hq).const_mul B).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0,hl.eventually_ge_atTop (‖p‖+1),
    hq.norm.eventually_le_const (lt_add_one _)] with i hi hj hk
  rw [capSource,cut_one hi (hk.trans hj),one_mul,Function.comp_apply]

variable {X : ℕ → Observable}

theorem capSource_mass (A : Mixed.Table u ν (Cloud.time F) X) (h : Cloud.Setup u F ν X)
    {l : ℕ → ℝ} (hl : Tendsto l u atTop) (hb : 0 < B) :
    ∃ J ≥ (1:ℝ), ∀ᶠ i in u, ∀ f : Point 2 → ℝ, CompactSource f → 0 ≤ f →
      f ≤ capSource B (l i) → (F i).mass f ≤ J := by
  have hc := capSource_tracks hl B
  have hd := (hl.eventually_gt_atTop 0).mono fun _ hi => capSource_applied hb hi
  obtain ⟨ht,hp⟩ := Decay.partition_limit A h hd hc
  refine ⟨_,hp.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  filter_upwards [hd,h.smooth,ht.eventually_le_const (lt_add_one _)] with i hi hi' hm f hf hf' he
  exact (Frame.mass_mono (by rw [h.state]; exact h.free) hi' hf
    hi.compact.choose_spec.1.compact hf' he).trans hm

theorem Units.capSource_le (h : Units t s x v K) (hb : scalePrice G.ν B) (L : ℝ) :
    G.source (cut L) (lengthLog t s x v) ≤ capSource (sourcePrice B K) L :=
  fun y => (h.field hb L y).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (chartDecay_le y) (sourcePrice_pos hb.1 h.one).le)
    (cut_mem _ _).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
