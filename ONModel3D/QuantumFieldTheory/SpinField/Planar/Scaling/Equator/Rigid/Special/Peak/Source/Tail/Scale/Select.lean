module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the regularity exponent before the chart. Only the radius and the finite constants use the chart bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Scale

variable {s : Schedule ν B} {W : Lattice.Window} {J U : ℝ} {n : ℕ}

open Equator.Quiet.Profile.Insertion (edge pricing)

def radius (T : Rate ν) (r : ℝ) := min (r/68) ((1/10^9)/T.margin)

theorem radius_pos (T : Rate ν) (hr : 0 < r) : 0 < radius T r := by
  have hp : 0 < T.margin := by linarith only [T.margin_ge]
  unfold radius
  positivity

theorem radius_le (T : Rate ν) (r : ℝ) : T.margin*radius T r ≤ 1/10^9 :=
  (le_div_iff₀' (show 0 < T.margin by linarith only [T.margin_ge])).mp (min_le_right ..)

theorem radius_lt (T : Rate ν) (hr : 0 < r) : 34*radius T r < r := by
  unfold radius
  linarith only [hr,min_le_left (r/68) ((1/10^9)/T.margin)]

def order (T : Rate ν) := 30/(T.E.α/2)

theorem order_pos (T : Rate ν) : 0 < order T := div_pos (by norm_num) (half_pos T.E.test.gain)

def field (C : ℝ) := (2*C)*2^(17/4:ℝ)

theorem field_unit (hc : 1 ≤ C) : 1 ≤ field C :=
  one_le_mul_of_one_le_of_one_le (by linarith only [hc]) (one_le_rpow (by norm_num) (by norm_num))

theorem select (hν : IsFreeBoundaryState betaChi ν) (T : Rate ν) (hL : 0 ≤ L)
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (hp : 1+30*ε ≤ p)
    (ho : Outer.Estimate ν p D J) (hc : 1 ≤ C) (hr : 0 < r) (hu : 1 ≤ U) (H : ℝ) :
    ∃ (s : Schedule ν (field C)) (n : ℕ), s.C = L ∧ s.D = H ∧
      Choice s n (radius T r) (order T) ε r C U J := by
  obtain ⟨P⟩ := pricing hν (zero_le_one.trans (field_unit hc))
  obtain ⟨K,hK,hk⟩ := edge
  obtain ⟨N,n,hn⟩ := Shield.separation ν
  obtain ⟨E,hE,he⟩ := Band.allow hν (field_unit hc)
  let s : Schedule ν (field C) :=
    ⟨P,T,L,K,C,H,max U (turn P U),N,T.E.α,zero_le_one.trans (field_unit hc),hk,hK,
      zero_le_one.trans hc,hn.pos.le,⟨T.E.test.gain,le_rfl⟩⟩
  exact ⟨s,n,rfl,rfl,radius_pos T hr,radius_le T r,radius_lt T hr,order_pos T,
    (div_mul_cancel₀ 30 (half_pos T.E.test.gain).ne').symm.le,hε,hL,le_rfl,le_rfl,
    hu.trans (le_max_left ..),le_max_left ..,le_max_right ..,hn,E,hE,D,p,he,ho,hp⟩

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
