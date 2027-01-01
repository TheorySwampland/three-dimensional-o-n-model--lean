module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the variable upper envelope from the uniform cost of the outer bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

structure Core (F : Frame) (R : ℝ) (z : Site) (f : Point 2 → ℝ) (X Y : Observable)
    (B C H M P : ℝ) : Prop where
  placement : Outer.Placement F R z
  law : IsFreeBoundaryState betaChi F.ν
  unit : 1 ≤ B
  source : PositiveSource f B
  thin : Band.Thin H f
  size : 0 ≤ H
  small : H*2^(17/4:ℝ) ≤ R^(1/8:ℝ)
  allow : Band.Allow F.ν B C
  charged : Remove.Charged F f z X M R
  distant : Distant F R Y P
  support : DependsOn Y (box (Outer.index F R) : Set Site)
  price : prediction Y (Outer.index F R) ≤ P

namespace Core

variable (h : Core F R z f X Y B C H M P)
include h

theorem time : 0 ≤ F.t :=
  exp_le_exp.mp ((by norm_num : exp 0 ≤ (10:ℝ)^6).trans h.placement.length)

theorem big : 1 ≤ R := le_trans (by norm_num) h.placement.radius

theorem smooth : F.ρ ∈ Ioc (0:ℝ) 1 :=
  ⟨h.placement.smooth.1,le_trans h.placement.smooth.2 (by norm_num)⟩

theorem positive : PositiveSource (Outer.field F R z f) B :=
  h.source.blank F (Outer.hole R) z

theorem unit_mass : 1 ≤ F.mass f :=
  Frame.mass_one h.law h.smooth.1 h.source.toCompactSource h.source.nonneg

theorem center : ∃ B' L, Center F (Outer.field F R z f) X B' M (F.mass f) L := by
  let B' := max B H
  have hB : 1 ≤ B' := h.unit.trans (le_max_left ..)
  have hp : PositiveSource (Outer.field F R z f) B' :=
    ⟨h.positive.toCompactSource,fun x => ⟨(h.positive.range x).1,
      (h.positive.range x).2.trans (le_max_left ..)⟩⟩
  have hh : Band.Thin B' (Outer.field F R z f) := fun x =>
    (h.thin.blank h.source F _ _ x).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  obtain ⟨L,hL,hl⟩ := Band.allow h.law hB
  refine ⟨B',L,hp,Frame.mass_mono h.law h.smooth.1 hp.toCompactSource
    h.source.toCompactSource hp.nonneg (Frame.blank_le h.source.nonneg F _ _),
    h.unit_mass,hL,h.charged.inner,?_⟩
  intro s hs w hw I hI
  have e : Center.Window F s := ⟨h.placement.length,hs,h.placement.smooth⟩
  have hx := Frame.band_sites (zero_lt_one.trans_le hs) hw (by linarith only [e.large])
    e.tolerance 0 (Outer.field F R z f)
  exact Band.inner hl h.time h.smooth hp hh hs hw (hx.mono hI)

theorem envelope (hs : R^(1/2:ℝ) ≤ s) :
    H*2^(17/4:ℝ) ≤ s^(1/4:ℝ) := by
  have hR := zero_lt_one.trans_le h.big
  refine h.small.trans (le_trans ?_ (rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/4)))
  rw [← rpow_mul (zero_le_one.trans h.big)]
  norm_num

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
