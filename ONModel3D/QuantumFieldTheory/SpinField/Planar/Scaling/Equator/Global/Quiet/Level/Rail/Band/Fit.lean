module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Advance
import Mathlib.Tactic.Linarith

/-! Verify both sides of the bracket for every partial reading
between the two horizontal cutoffs. This allows the opposite
contact to have been read first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Pivot.Tent (score_order)
open Strong.Hinge (arc)
open scoped RealInnerProductSpace

namespace Plan

variable {e θ r h d q w : ℝ} {z : ℂ} {P X : Set ℂ} (p : Plan e θ r h d q w)
include p

theorem witness_front (hz : z ∈ front (θ,r) h d q) : witness θ r (stereo z) := by
  obtain ⟨t,_,ht⟩ := (mem_tube_altitude p.angle p.radius).mp (front_tube p.time.1.le hz)
  exact ⟨t,ht⟩

theorem witness_total (hu : P ⊆ front (θ,r) h d q) (hz : z ∈ P ∪ remote (θ,r) h d) :
    witness θ r (stereo z) := by
  rcases hz with hz|hz
  · exact p.witness_front (hu hz)
  obtain ⟨t,_,ht⟩ := (remote_altitude p.angle p.radius hz).1
  exact ⟨t,ht⟩

theorem fixed (hu : P ⊆ front (θ,r) h d q)
    (hz : z ∈ Rail.upper P (remote (θ,r) h d) p.old p.fresh (4*w) w (thick d q) (high e θ r))
    (ht : 0 < coord p.old (stereo z)) : z ∈ Strong.Hinge.arc p.old 8 := by
  rcases hz with hz|hz
  · exact (p.old_below hz.2 (p.witness_total hu hz.1)).trans_le (score_order _
      (by linarith only [(abs_le.mp (left_bend p.sign p.angle p.radius)).2]
        : (bends e θ r).1 ≤ 8) (stereo_unit z))
  exact p.high_transfer hz (le_of_not_gt (fun h' => ht.not_ge
    (le_of_lt (p.right (p.nesting hz.1.1) h'))))

theorem first (hu : P ⊆ front (θ,r) h d q)
    (hz : z ∈ common P p.old (4*w) (bend r) ∩ p.fresh.disk (2*w)) :
    z ∈ p.fresh.upper (low e θ r) w (thick d q) := by
  have ht : 0 < p.old.score (-8) (stereo z) ∨
      z ∈ gate p.old 0 ∧ z ∈ tube (θ,r) (-d) h := by
    rcases hz.1 with hd|hd
    · rcases hd.2 with hh|hh
      · exact .inl hh
      exact .inr ⟨hh.1,front_tube p.time.1.le (show z ∈ front (θ,r) h d q from
        .inl (p.into_old hh.2))⟩
    exact .inr ⟨hd.2,front_tube p.time.1.le (hu hd.1.1)⟩
  rcases ht with ht|⟨hg,ht⟩
  · exact p.low_from_disk hz.2 ht
  rcases lt_or_ge 0 (coord p.fresh (stereo z)) with hh|hh
  · exact p.upper_from_right hz.2 hh ht (-6)
  obtain ⟨s,_,hs⟩ := (mem_tube_altitude p.angle p.radius).mp ht
  exact p.low_sector hz.2 ⟨s,hs⟩ hg hh

theorem last (hu : P ⊆ front (θ,r) h d q)
    (hz : z ∈ (P ∪ remote (θ,r) h d) ∩ p.fresh.disk (2*w)) :
    z ∈ p.fresh.upper (high e θ r) w (thick d q) := by
  rcases lt_or_ge 0 (coord p.fresh (stereo z)) with hh|hh
  · have ht := p.nesting hz.2
    have hp := hz.1.resolve_right (fun h' =>
      disjoint_left.mp p.no_remote ⟨h',ht⟩ (p.right ht hh))
    exact p.upper_from_right hz.2 hh (front_tube p.time.1.le (hu hp)) 6
  exact p.high_ring hz.2 (p.witness_total hu hz.1) hh

theorem fit (hl : front (θ,r) h d (2*q) ⊆ P) (hu : P ⊆ front (θ,r) h d q)
    (hx : X ⊆ front (θ,r) h d q \ P) (hj : X ⊆ p.fresh.disk (2*w)) :
    Bracket P (remote (θ,r) h d) X p.old p.fresh (4*w) (bend r) (drift d q) w (thick d q)
      (low e θ r) (high e θ r) := by
  have hr {z : ℂ} (hz : z ∈ X) : q < along (stereo z) :=
    ((hx hz).1.resolve_left (fun ht => (hx hz).2 (hl (.inl ht)))).2
  have hg : X ⊆ gate p.old 0 := by
    intro z hz
    change coord p.old (stereo z) < 0
    rw [p.axis]
    exact neg_neg_of_pos (p.length.trans (hr hz))
  have hi {z : ℂ} (hz : z ∈ X) (c : ℝ) :=
    p.upper_from_right (hj hz) (p.on_right (hr hz)) (front_tube p.time.1.le (hx hz).1) c
  refine ⟨p.visible.1,p.visible.2,by linarith only [p.size],by linarith only [p.size],
    p.nesting,p.fill.trans (subset_union_left.trans hl),p.low_before.trans hl,p.high_after.trans hl,
    p.no_remote,hg,hj,?_,fun _ => p.fixed hu,?_,?_⟩
  · rintro z (hz|hz)
    · exact p.read (hu hz.1.1) hz.1.2 hz.2
    exact p.read (hx hz).1 (p.nesting (hj hz)) (hg hz)
  · rintro z (hz|hz)
    · exact p.first hu hz
    exact hi hz (-6)
  rintro z (hz|hz)
  · exact p.last hu hz
  exact hi hz 6

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
