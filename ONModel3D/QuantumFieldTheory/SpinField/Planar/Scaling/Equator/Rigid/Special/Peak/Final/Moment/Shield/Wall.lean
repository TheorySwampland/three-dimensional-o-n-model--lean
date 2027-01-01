module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two separated regions may lie in either order relative to the translated screen. In either order this gives the same pairing bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

structure Field (F : Frame) (f g : Point 2 → ℝ) (x : Point 2) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  smooth : 0 < F.ρ
  fine : F.ρ + exp (-F.t) ≤ 2
  first : CompactSource f
  second : CompactSource g
  nonneg : 0 ≤ f
  inc : f ≤ g
  localize : ∀ y, 1 < dist y x → g y = f y

structure Small (F : Frame) (l : ℝ) : Prop where
  positive : 0 < l
  tiny : 10^7*l ≤ 1
  many : 1 ≤ l*exp F.t

def Wall (F : Frame) (f g : Point 2 → ℝ) (p : Point 2) (A r ε : ℝ) :=
  ∃ (t : Site) (R d : ℕ), dist (F.position t) p ≤ 1 ∧
    A*exp F.t ≤ R ∧ (d:ℝ) ≤ 4*r*A*exp F.t ∧
    Screen F f (-t) R d ε ∧ Screen F g (-t) R d ε

def Split (F : Frame) (z : Site) (f g : Point 2 → ℝ) (l ε : ℝ) :=
  F.Pairing f z l l ε ∧ F.Pairing g z l l ε

def Joint (F : Frame) (z : Site) (x : Point 2) (f g : Point 2 → ℝ) (l ε : ℝ) :=
  10 ≤ ‖x‖ ∧ 10 < dist (F.position z) x ∧
    ∃ t R d, Screen F f t R d ε ∧ Opposite t R d (F.site (g-f)) (envelope F z l)

theorem by_origin (h : Field F f g x) (hl : Small F l) (hr : 1 ≤ r)
    (hs : Wall F f g 0 16 r ε) (hz : 100*r < ‖F.position z‖) :
    Split F z f g l ε := by
  obtain ⟨t,R,d,ht,hR,hd,hf,hg⟩ := hs
  have hi : move (-t) (F.region 0 l) ⊆ box R := by
    refine near_move ht hR fun i hh => ?_
    have he := close_region hl.positive hl.many hl.tiny hh
    rw [Frame.position_zero] at he
    linarith only [he]
  have hj : Disjoint (move (-t) (F.region z l)) (box d) := by
    refine far_move ht hd fun i hh => ?_
    have he := dist_triangle_left (F.position z) 0 (F.position i)
    rw [dist_zero_right (F.position z)] at he
    linarith only [he,hz,hr,close_region hl.positive hl.many hl.tiny hh]
  exact ⟨⟨h.free,h.smooth,h.first,h.nonneg,fun hp hq =>
    hf.pair h.free h.smooth h.first h.nonneg hi hj hp hq⟩,
    ⟨h.free,h.smooth,h.second,h.nonneg.trans h.inc,fun hp hq =>
    hg.pair h.free h.smooth h.second (h.nonneg.trans h.inc) hi hj hp hq⟩⟩

theorem by_sensor (h : Field F f g x) (hl : Small F l) (hr : 1 ≤ r)
    (hs : Wall F f g x (128*r) r ε) (hz : dist (F.position z) x ≤ 100*r)
    (hx : 10000*r^2 ≤ 1 + ‖x‖) : Split F z f g l ε := by
  obtain ⟨t,R,d,ht,hR,hd,hf,hg⟩ := hs
  have hi : move (-t) (F.region z l) ⊆ box R := by
    refine near_move ht hR fun i hh => ?_
    linarith only [dist_triangle (F.position i) (F.position z) x,hz,hr,
      close_region hl.positive hl.many hl.tiny hh]
  have hj : Disjoint (move (-t) (F.region 0 l)) (box d) := by
    refine far_move ht hd fun i hh => ?_
    have he := dist_triangle_left (F.position 0) x (F.position i)
    rw [Frame.position_zero,dist_zero_left] at he
    have hu := close_region hl.positive hl.many hl.tiny hh
    rw [Frame.position_zero] at hu
    nlinarith only [he,hx,hr,hu]
  refine ⟨⟨h.free,h.smooth,h.first,h.nonneg,?_⟩,⟨h.free,h.smooth,h.second,h.nonneg.trans h.inc,?_⟩⟩
  · intro X Y M N hp hq
    change |cov F f X Y| ≤ _
    rw [Source.Insertion.cov_comm,mul_right_comm ε]
    exact hf.pair h.free h.smooth h.first h.nonneg hi hj hq hp
  intro X Y M N hp hq
  change |cov F g X Y| ≤ _
  rw [Source.Insertion.cov_comm,mul_right_comm ε]
  exact hg.pair h.free h.smooth h.second (h.nonneg.trans h.inc) hi hj hq hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
