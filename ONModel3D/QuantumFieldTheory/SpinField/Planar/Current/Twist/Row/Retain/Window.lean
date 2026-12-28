module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Periodic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Digital

/-! The terminal chart consists of whole tiles. Each has full dyadic
volume even if its lattice coordinates are negative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget Height Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Region (position place place_position position_place position_step place_mem mem_iff)
open Height.Experiment (law)
open scoped ENNReal Classical

open Bridge.Prediction (region mem_region)
open Critical (mem_box_norm)
open MeasureTheory

variable {P : Side} {o : Cube P} {s N M v : ℕ} {b : Surface.Face}
    {Ω : Type} [MeasurableSpace Ω] {z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω}

def window (o : Cube P) (s N : ℕ) (b : Surface.Face) :=
  ((box (3*s)).filter (· ∈ Surface.part s N b)).image (place o)

theorem window_iff (hp : 2*(4*s+1) < P.val) {x : Cube P} :
    x ∈ window o s N b ↔ position o x ∈ Surface.part s N b := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy,hb⟩ := Finset.mem_filter.mp hy
    rwa [position_place (by omega : 2*(3*s) < P.val) o hy]
  intro hx
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Critical.Cut.box_subset (by omega : 2*s ≤ 3*s) (Surface.part_box hx),hx⟩,
    place_position ..⟩

theorem window_inside (hp : 2*(4*s+1) < P.val) : window o s N b ⊆ ball (3*s) o :=
  fun _ hx => mem_iff.mpr (Critical.Cut.box_subset (by omega : 2*s ≤ 3*s)
    (Surface.part_box ((window_iff hp).mp hx)))

theorem window_whole (hp : 2*(4*s+1) < P.val) (hv : v ≤ N)
    {x : Cube P} (hx : x ∈ window o s N b) :
    Displace.Whole (position o) (place o) (Displace.cell (position o)
      (window o s N b) v (position o x)) v (position o x) := by
  have h (y : Site) (hy : tile v y = tile v (position o x)) :
      y ∈ Surface.part s N b := (Surface.part_congr (tile_mono hv hy)).mpr ((window_iff hp).mp hx)
  refine ⟨fun i => ?_,fun i _ => place_position _ _,fun y hy =>
    position_place (by omega : 2*(2*s) < P.val) o (Surface.part_box (h y hy))⟩
  rw [Displace.cell,Finset.mem_filter]
  exact and_iff_right_of_imp fun hi => (window_iff hp).mpr (h _ hi)

theorem Stage.targets_card (hp : 2*(4*s+1) < P.val) (hv : z.s.v ≤ N)
    (hl : z.loc = position o) (ht : z.ends = window o s N b) :
    ∀ x ∈ z.ends, (2^z.s.v)^3 ≤ (z.targets x).card := by
  intro x hx
  rw [ht] at hx
  have h := (window_whole hp hv hx).chart.size
  rw [Stage.targets,hl,ht]
  change (2^z.s.v)^3 ≤
    (Displace.cell (position o) (window o s N b) z.s.v (position o x)).card
  exact_mod_cast h

private theorem far {y x : Site} (hy : y ∈ box (2*s)) (hx : x ∈ region y s) :
    x ∈ box (3*s) := by
  rw [mem_box_norm]
  have h := mem_box_norm.mp (mem_region.mp hx)
  have h' := mem_box_norm.mp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at h' ⊢
  have hs := norm_add_le (x-y) y
  rw [sub_add_cancel] at hs
  linarith only [hs,h,h']

private theorem outer {x y : Site} {K : ℝ}
    (hk : (K+1)*(2:ℝ)^v ≤ s) (he : enlarged K v y x) :
    x ∈ region y s := by
  refine Height.Local.inside_region (((inside_cell v y).symm.trans he).mono ?_)
  linarith only [hk,show 0 < (2:ℝ)^v by positivity]

theorem Stage.Separated.of_ball (hp : 2*(4*s+1) < P.val)
    (hg : z.graph = Region.graph P) (hl : z.loc = position o)
    (ht : z.ends = window o s N b) (hx : z.start ∉ ball (3*s) o)
    (hK : (M:ℝ)+2 ≤ z.K) (hs : (z.K+1)*(2:ℝ)^z.s.v ≤ s) :
    z.Separated M := by
  have cy (y) (hy : y ∈ z.ends) : position o y ∈ box (2*s) :=
    Surface.part_box ((window_iff hp).mp (ht ▸ hy))
  constructor
  · intro y hy he
    have hu : enlarged z.K z.s.v (z.loc y) (z.loc z.start) := he
    rw [hl] at hu
    exact hx (mem_iff.mpr (far (cy y hy) (outer hs hu)))
  intro y hy i hi _ j hj hm
  rw [hg] at hj
  rw [hl] at hm
  have hu : ¬enlarged z.K z.s.v (z.loc y) (z.loc i) := hi
  rw [hl] at hu
  have hn : M*2^z.s.v ≤ s := by
    have hh := (mul_le_mul_of_nonneg_right (by linarith only [hK] : (M:ℝ) ≤ z.K+1)
      (show 0 ≤ (2:ℝ)^z.s.v by positivity)).trans hs
    exact_mod_cast hh
  have hj' := far (cy y hy) (Bridge.Prediction.region_mono _ hn hm)
  have he := position_step (by omega : 2*(3*s+1) < P.val) o i j hj hj'
  exact Long.Cone.State.near_outside hK hu (by rwa [norm_sub_rev]) hm

namespace Stage

open Bridge
open Relative.Probe (frame_span)
open NonGaussian.Threshold (free_at_chi)
local notation "ν" => XY.freeState betaChi

variable {B : ℕ} {σ R d : ℝ} {r : Arrival.Demand} {x : Cube P} {q : Cube P → ℝ}

/-- At each fixed scale these comparisons are simultaneous in the
phase of the lattice, the exterior radii and the entrance point. -/
def Access (P : Side) (M B v : ℕ) (σ R : ℝ) (r : Arrival.Demand) :=
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω), z.graph = Region.graph P →
  ∀ (o x a : Cube P) (q : Cube P → ℝ), 0 ≤ q → q ≤ 1 →
    (∀ i, z.loc i ∈ region (z.loc x) (M*2^v) → place o (z.loc i) = i) →
    (∀ y ∈ region (z.loc x) (M*2^v), q (place o y) = 1) →
    let S := z.probe (place o) x a q
    S.Bounds ν v ∧ S.Wide r v ∧
      ∀ p : Layer, p.s.v = v → S.o = p.anchor → S.Ready M v → p.Rate S ν σ R B

theorem Intact.fresh_clock (h : z.Intact o (M*2^z.s.v))
    (hK : (M:ℝ)+1 ≤ z.K) (hx : x ∈ z.ends) (hq : z.Fresh x q) :
    ∀ y ∈ region (z.loc x) (M*2^z.s.v), q (place o y) = 1 := by
  obtain ⟨_,hr,hc⟩ := h x hx
  intro y hy
  have hm : z.hit x (place o y) := by
    change enlarged z.K z.s.v (z.loc x) (z.loc (place o y))
    rw [hr y hy]
    exact Height.Local.centered hy hK
  exact (hq.2.2 _ hm).trans (hc y hy)

theorem Access.panel (h : Access P M B z.s.v σ R r) (hg : z.graph = Region.graph P)
    (hc : z.Intact o (M*2^z.s.v)) (hM : 16 ≤ M) (hK : (M:ℝ)+1 ≤ z.K)
    (hu : z.initial ≤ 1) (hx : x ∈ z.ends) (hq : z.Fresh x q) :
    Panel ν z.s.v z.graph q z.loc (z.panel x) := by
  have hl := (hc x hx).1
  have he := hc.fresh_clock hK hx hq
  let S := z.probe (place o) x z.start q
  have hb : S.Bounds ν z.s.v := (h z hg o x z.start q hq.1 (hq.2.1.trans hu) hl he).1
  have hw (i : Cube P) (hi : i ∈ z.panel x) :
      z.loc i ∈ region (z.loc x) (M*2^z.s.v) :=
    Bridge.Prediction.region_mono _ (Nat.mul_le_mul_right _ hM)
      (Relative.Probe.frame_outside _ _ (mem_panel.mp hi))
  refine ⟨?_,fun _ hi _ hj => frame_span (mem_panel.mp hj) (mem_panel.mp hi),?_,
    hb.lower,hb.twice free_at_chi⟩
  · exact fun i hi j hj he' => (hl i (hw i hi)).symm.trans
      ((congrArg (place o) he').trans (hl j (hw j hj)))
  intro i hi
  simpa only [hl i (hw i hi)] using he _ (hw i hi)

theorem Access.interior (h : Access P M B z.s.v σ R r) (hg : z.graph = Region.graph P)
    (hc : z.Intact o (M*2^z.s.v)) (hK : (M:ℝ)+1 ≤ z.K) (hu : z.initial ≤ 1)
    (hx : x ∈ z.ends) (hq : z.Fresh x q) {a : Cube P}
    (ho : z.loc a ∉ region (z.loc x) (M*2^z.s.v))
    (p : Layer) (hv : p.s.v = z.s.v) (hp : z.loc x = p.anchor) :
    let S := z.probe (place o) x a q
    0 < S.row z.s.v → S.Ready M z.s.v ∧ S.Wide r z.s.v ∧ p.Rate S ν σ R B := by
  intro S ht
  obtain ⟨hl,hr,_⟩ := hc x hx
  have he := hc.fresh_clock hK hx hq
  have hs : S.Ready M z.s.v := ⟨hq.1,hq.2.1.trans hu,hl,hr,he,ho,ht⟩
  obtain ⟨_,hw,hp'⟩ := h z hg o x a q hq.1 (hq.2.1.trans hu) hl he
  exact ⟨hs,hw,hp' p hv hp hs⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
