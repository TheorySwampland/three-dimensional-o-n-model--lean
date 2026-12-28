module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
import Mathlib.Tactic.FieldSimp

/-! The scale used in the magnetic law also multiplies the sampled
links, their quadratic envelope, and the field at every point of
the realization. The same free tail works at all fixed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision (UnitFn adjust)
open Collision.Ring (spinUnit link cube avg reach Gauge)
open FirstZero.Return (Tail)
open FirstZero.Orbit (change Priced)
open IntegerCharge.Growth.Price (Shape envelope)
open Reheat (profile)
open scoped Topology

variable {D c : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {U : Tail}
    {S : LatticeFamily}

def gauge (U : Tail) (d : Spacing) (hs : Shape (profile P)) : Gauge :=
  ⟨U.val,fun r => d.val^2 * envelope (profile P) r,fun r => d.val^2 * profile P r,
    U.property,fun {_} hr => mul_pos (sq_pos_of_pos d.property) (hs.envelope_pos hr),
    fun {_} hr => mul_pos (sq_pos_of_pos d.property) (hs.pos hr)⟩

theorem Bounds.priced (h : Bounds (profile P)) (d : Spacing) (hs : Shape (profile P))
    {L : Filter ℝ} (hp : ∀ᶠ r in L, 0 < r) : Priced (gauge U d hs) L := by
  intro B hB
  obtain ⟨C,hC,ht⟩ := h.price hs hB
  refine ⟨C,hC,hp.mono fun r hr => ?_⟩
  simp only [gauge]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (ht r hr) (sq_nonneg _)

theorem Bounds.distant_gauge (h : Bounds (profile P)) (d : Spacing) (hs : Shape (profile P)) :
    Tendsto (gauge U d hs).radial atTop (𝓝 0) := by
  simpa only [gauge,mul_zero] using h.distant.const_mul (d.val^2)

theorem Sparse.box (h : Sparse b u P U) (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (d : Spacing) (hs : Shape (profile P)) :
    BoxBound (state b) (adjust d (multiplier b)) (gauge U d hs) := by
  refine ⟨2/c, by positivity,fun r hr => h.eventually ?_⟩
  filter_upwards [lattice_box h.increasing.tendsto_atTop h.mass h.field hD hc hd hs hr] with i hi
  simp only [state,spinUnit_adjust,gauge,mul_pow]
  convert mul_le_mul_of_nonneg_left hi (sq_nonneg d.val) using 1 <;> ring

theorem Sparse.control (h : Sparse b u P U) (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (ho : Origin D P) (hb : Bounds (profile P)) (d : Spacing) (hs : Shape (profile P)) :
    Control (state b) (adjust d (multiplier b)) (gauge U d hs) := by
  have hp := sq_pos_of_pos d.property
  have hv := h.increasing.tendsto_atTop
  refine ⟨fun n => Active.band (b n),
    fun {_ _} hr hrt => mul_le_mul_of_nonneg_left (hs.envelope_anti hr hrt) hp.le,
    fun {_ _} hr hrt => mul_le_mul_of_nonneg_left (hs.anti hr hrt) hp.le,
    fun {_} hr => mul_le_mul_of_nonneg_left (hs.le_envelope hr) hp.le,?_,?_,?_,
    fun {_} hr => (hs.continuous hr).const_mul _,?_,?_,?_⟩
  · intro r hr
    simp only [gauge]
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs.factor4 hr) hp.le
  · refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [self_mem_nhdsWithin,hb.singular.eventually_ge_atTop (B / d.val^2)] with r hr hB
    exact (div_le_iff₀' hp).mp (hB.trans (hs.le_envelope hr))
  · intro t ht
    obtain ⟨r,hr,hrt,he⟩ := hs.record ht
    refine ⟨r,hr,hrt,fun {s} hs' hsr => ?_⟩
    simp only [gauge]
    rw [mul_left_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (hs.record_le hr he hs' hsr) hp.le
  · intro r hr
    refine h.eventually ?_
    filter_upwards [lattice_edge hv h.field hs hr] with n hn i j hij
    simp only [link_adjust,gauge]
    rw [mul_left_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_left (hn i j hij) hp.le
  · intro x y hxy ε hε
    obtain ⟨δ,hδ,hn⟩ := lattice_near hv h.field ho hxy (div_pos hε hp)
    refine ⟨δ,hδ,h.eventually ?_⟩
    filter_upwards [hn] with n hn i j hi hj
    rw [link_adjust,Gauge.kernel]
    simp only [gauge,← mul_sub,abs_mul,abs_of_pos hp]
    exact (lt_div_iff₀' hp).mp (hn i j hi hj)
  · refine ⟨2/c*4^3,by positivity,fun r hr => h.eventually ?_⟩
    filter_upwards [lattice_row hv h.mass h.field hD hc hd hs hr] with n hn x i hi
    simp only [avg_adjust,gauge]
    rw [mul_left_comm (2/c*4^3)]
    exact mul_le_mul_of_nonneg_left (hn x i hi) hp.le

theorem Origin.realize (ho : Origin D P) (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (hb : Bounds (profile P)) (hS : IsRawField S) (d : Spacing) :
    ∃ (ν : Path) (z : UnitFn) (U : Tail),
      Realized ν S z (change d P) U ∧ Control ν z (gauge U d (hb.shape ho)) ∧
      BoxBound ν z (gauge U d (hb.shape ho)) := by
  obtain ⟨b,u,U,h⟩ := ho.sparse
  have ht := h.control hD hc hd ho hb d (hb.shape ho)
  exact ⟨_,_,U,⟨ht.separated le_rfl,hS,h.limit hS d⟩,ht,h.box hD hc hd d (hb.shape ho)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
end
