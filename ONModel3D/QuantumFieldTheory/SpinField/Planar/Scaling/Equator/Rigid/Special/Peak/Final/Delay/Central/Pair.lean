module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Rig
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place the measured scalar and the displaced point at a common pair of
separated walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

structure Ready (F : Frame) (w : Window) (G : Rig F.ν) (a q t : ℝ) : Prop where
  chain : Source.Cloud.Slice F G.V.C a q t w.v
  prepared : F.Ready G.V.P w.v
  sensor : ∀ x : Point 2, ‖x‖ ≤ F.ρ → Wall.Sensor F G.V.P G.probe x
  inner : w.v ≤ w.u
  room : 2*G.V.P.U*F.ρ ≤ w.v
  outer : 1 ≤ w.f
  slow : q ≤ G.V.σ/2
  power : q ≤ 1/8
  counter : |F.correction 1 0 0 / a| ≤ G.V.D
  shift : ∀ v ∈ Icc (0:ℝ) 1, |codim F.ν (F.t + v) - codim F.ν F.t| ≤ G.V.D*a*v
  size : (G.ns:ℝ) ≤ w.v*exp F.t
  boxes : (G.np:ℝ) ≤ w.v*exp F.t
  large : 10^6 ≤ exp F.t

structure Pair (F : Frame) (w : Window) (G : Rig F.ν) (a q t b d : ℝ) (x : Point 2)
    : Prop extends Ready F w G a q t where
  wall : G.V.T.margin*b = d
  small : 10^6*d ≤ 1
  innerWall : w.u ≤ b
  gap : 10^7*d ≤ ‖F.position (siteAt F x)‖
  clear : 4*w.u ≤ ‖x‖

variable {G : Rig F.ν}

theorem Ready.offset (h : Ready F w G a q t) (x : Point 2) :
    ‖x - F.position (siteAt F x)‖ ≤ F.ρ := by
  rw [← dist_eq_norm,dist_comm]
  exact (F.position_dist x).trans (by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.prepared.large)

namespace Pair
variable (h : Pair F w G a q t b d x)
include h

theorem pos : 0 < b := h.prepared.positive.trans_le (h.inner.trans h.innerWall)

theorem le : b ≤ d := by
  linarith only [G.V.T.margin_mul h.pos.le,h.wall,h.pos]

theorem thin : 8*d ≤ 1 := by linarith only [h.small]

theorem lower : w.v ≤ d := (h.inner.trans h.innerWall).trans h.le

theorem count : 1 ≤ d*exp F.t :=
  h.prepared.large.trans (mul_le_mul_of_nonneg_right
    ((h.prepared.radius.trans h.prepared.room).trans h.lower) (exp_pos _).le)

theorem pairing (hf : PositiveSource f G.B) :
    F.Pairing f (siteAt F x) d d G.V.N :=
  Frame.pairing G.V.P.free h.prepared.smooth hf.toCompactSource hf.nonneg G.separate
    (h.size.trans (mul_le_mul_of_nonneg_right h.lower (exp_pos _).le)) h.count
    (by linarith only [h.gap])

theorem point (hf : PositiveSource f G.B) (y : Point 2) :
    Paid (F.region (siteAt F y) d) (F.site f) (F.point y)
      (Wall.pointFee G.V.P G.probe*d^(-(3/4:ℝ))) := by
  have hs := h.sensor _ (h.offset y)
  have he := hs.full (h.room.trans h.lower) h.thin hf (siteAt F y)
  rw [← Frame.point_shift,sub_add_cancel] at he
  exact he

theorem origin (hf : PositiveSource f G.B) :
    Paid (F.region 0 d) (F.site f) (F.point 0)
      (Wall.pointFee G.V.P G.probe*d^(-(3/4:ℝ))) := by
  have hs := h.sensor 0 (by rw [norm_zero]; exact h.prepared.smooth.le)
  have he := hs.full (h.room.trans h.lower) h.thin hf 0
  rw [shift_zero] at he
  exact he

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
