module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the centered scalar and the displaced point by two marks at one
chosen intermediate radius. -/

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

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

def sensor (F : Frame) (x : Point 2) (u : ℝ) (f : Point 2 → ℝ) :=
  F.mask u (siteAt F x) f (shift (siteAt F x) F.bare)

def probe (F : Frame) (a : ℝ) (x : Point 2) (u : ℝ) (f : Point 2 → ℝ) :=
  cov F f (corrected F a u u 0 0 f) (sensor F x u f)

structure Aperture (F : Frame) (w : Window) (G : Rig F.ν) (a q t b d : ℝ)
    (x : Point 2) (u : ℝ) : Prop extends Pair F w G a q t b d x where
  radius : u ∈ Icc w.u b
  narrow : F.ρ ≤ u^3

namespace Aperture

variable (h : Aperture F w G a q t b d x u)
include h

theorem above : w.v ≤ u := h.inner.trans h.radius.1

theorem range : u ∈ Ioc (0:ℝ) 1 :=
  ⟨h.prepared.positive.trans_le h.above,h.radius.2.trans h.inside⟩

theorem ready : F.Ready G.V.P u :=
  h.prepared.extend h.above (by linarith only [h.radius.2,h.le,h.thin])

theorem scalar_error (hf : Local G f) :
    Paid (F.region 0 d) (F.site f)
      (actual F a w.u 0 0 f - corrected F a u u 0 0 f)
      (G.V.fee*b^(-(5:ℝ))*u^(G.V.σ/2)) := by
  have hp := Source.Expansion.comparison h.chain h.prepared h.wall h.thin G.V.exponent h.slow
    G.V.edge G.V.pos hf.source G.V.holder (h.regular hf) h.counter ⟨h.inner,h.innerWall⟩
  have hi := hp.2 u ⟨h.above,h.radius.2⟩
  rw [max_eq_right h.radius.1] at hi
  exact hi

theorem point_error (hf : Local G f) :
    Paid (F.region (siteAt F x) d) (F.site f) (F.point x - sensor F x u f)
      (Wall.spinFee G.V.P G.probe*u) := by
  have hp := h.offset x
  have he := (Wall.sensor (h.sensor _ hp) hp (h.room.trans h.above)
    (by linarith only [h.thin,h.le,h.radius.2]) h.narrow hf.source (siteAt F x)).1
  rw [sub_add_cancel] at he
  exact he.extend (F.region_mono _ (h.radius.2.trans h.le))

theorem leftLeg :
    Leg F G.V.P d 0 (corrected F a u u 0 0) (G.V.high * u^(-(7:ℝ))) := by
  have hs := h.range
  have he := h.chain.chain G.V.T u ⟨h.above,hs.2⟩ u ⟨le_rfl,by linarith only [hs.1]⟩
  exact Source.Expansion.corrected_leg h.ready ⟨le_rfl,h.radius.2.trans h.le⟩
    h.thin he h.chain.size G.V.field
    (counter_le h.chain h.counter ⟨h.above,le_rfl⟩ hs.2 G.V.T)

theorem rightLeg (hk : Tariff G K) :
    Leg F G.V.P d (siteAt F x) (sensor F x u) (K*u^(-(1:ℝ))) := by
  have hp : Posted F G.V.P d (siteAt F x) (sensor F x u)
      (Source.Expansion.bill F G.V.P u F.bare) :=
    Source.Expansion.post h.ready (h.radius.2.trans h.le)
      F.bare_bounded (F.bare_support _) (siteAt F x)
  refine ⟨_,_,_,_,0,hp,hp,?_,fun f => by simp⟩
  rw [abs_zero,mul_zero,zero_mul,add_zero]
  have hu := h.range
  have he := h.chain.chain G.V.T u ⟨h.above,hu.2⟩ u ⟨le_rfl,by linarith only [hu.1]⟩
  have hh := Wall.bare G.V.T h.ready.time hu he.prepared.room
  unfold Source.Expansion.bill
  refine (mul_le_mul_of_nonneg_left hh G.V.P.wall.pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hk.pole (rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by norm_num))
    (rpow_nonneg hu.1.le _) hk.pos.le

end Aperture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
