module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Long
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaled window uses the price of the original field as its
partition bound. No smallness of the total mass is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ}

open Source.Tail
open Source.Tail.Band (Allow)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {R : ℝ}
variable {L J P N : ℝ} {X Y : Observable}

structure Large (F : Frame) (z : Site) (f : Point 2 → ℝ) (Y : Observable)
    (M B R P C : ℝ) : Prop where
  positive : PositiveSource f M
  bounded : 1 ≤ M
  unit : 1 ≤ B
  sparse : Sparse B f
  time : 0 ≤ F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  allow : Allow F.ν M C
  high : 1 ≤ C
  remote : Source.Tail.Distant F R Y P
  support : DependsOn Y (box (Outer.index F R) : Set Site)
  price : prediction Y (Outer.index F R) ≤ P
  distance : ‖F.position z‖ = R

namespace Large

variable (h : Large F z f Y M B R P C)
include h

theorem distant : Source.Tail.Distant (frame F B) (R/B) Y P := by
  refine ⟨h.remote.invariant,?_,?_⟩
  · rw [Unit.time (zero_lt_one.trans_le h.unit),show R/B*(exp F.t*B) = R*exp F.t by have := zero_lt_one.trans_le h.unit; field_simp]
    exact h.remote.reading
  rw [Source.Tail.wall,Unit.time (zero_lt_one.trans_le h.unit),
    show R/B*(exp F.t*B) = R*exp F.t by have := zero_lt_one.trans_le h.unit; field_simp]
  exact h.remote.price

theorem window (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : Remove.Charged F f z X K R) :
    Outer.Window (frame F B) (R/B) z (pull F B f) X Y (B^3 / ratio F B * M)
      K (F.mass f) C P := by
  have hb := zero_lt_one.trans_le h.unit
  refine ⟨pulled hb F h.positive,(mass hb F f).le,
    Frame.mass_one hν h.smooth.1 h.positive.toCompactSource h.positive.nonneg,h.high,
    ?_,?_,h.distant,?_,?_⟩
  · intro s hs
    rw [outer hb,truncated hb,site hb]
    have he := hx.inner _ (one_le_mul_of_one_le_of_one_le h.unit hs)
    apply he.extend
    rw [← region hb]
    apply Frame.region_mono
    exact div_le_self (by norm_num) h.unit
  · intro s hs w hw D hd
    rw [outer hb] at hd ⊢
    exact profile_band h.allow h.time ⟨h.smooth.1,h.smooth.2.trans (by norm_num)⟩
      (h.positive.blank F _ _) h.bounded h.unit (h.sparse.blank h.positive.nonneg h.unit F R z) hs hw hd
  · rw [index hb]; exact h.support
  rw [index hb]; exact h.price

end Large

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
