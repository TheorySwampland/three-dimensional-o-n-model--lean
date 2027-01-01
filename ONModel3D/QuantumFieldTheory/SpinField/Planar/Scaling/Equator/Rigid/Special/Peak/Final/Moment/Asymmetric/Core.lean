module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Clear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The near and far openings leave the same compact core untouched.
The unit is chosen before computing any prediction prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

def unitSize (d : ℝ) := 10^12*d

def core (F : Frame) (c : Point 2) (d J : ℝ) (f : Point 2 → ℝ) :=
  F.removed (d/J) (siteAt F c) f

structure Core (F : Frame) (z : Site) (f f₀ : Point 2 → ℝ) (c : Point 2)
    (d J R M : ℝ) : Prop where
  original : PositiveSource f M
  source : PositiveSource f₀ M
  bounded : f₀ ≤ f
  intact : core F c d J f ≤ f₀
  length : 10^6 ≤ exp F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  depth_eq : d = depth c
  large : 10^10 ≤ d
  unit : 1 ≤ J
  distance : ‖F.position z‖ = R
  remote : 10^16*d ≤ R

namespace Core

variable (h : Core F z f f₀ c d J R M)
include h

theorem size : 1 ≤ d := by linarith only [h.large]

theorem scale : 1 ≤ unitSize d := by unfold unitSize; linarith only [h.large]

theorem setting : Center.Window F (unitSize d) := ⟨h.length,h.scale,h.smooth⟩

theorem offset : dist c (F.position (siteAt F c)) ≤ 1 := by
  rw [dist_comm]
  exact (F.position_dist c).trans (exp_le_one_iff.mpr (by
    have he := one_le_exp_iff.mp (show 1 ≤ exp F.t by linarith only [h.length])
    exact neg_nonpos.mpr he))

theorem near (y : Point 2) (hy : core F c d J f y ≠ 0) : ‖y‖ ≤ unitSize d := by
  have hd := zero_lt_one.trans_le h.size
  have hp := div_pos hd (zero_lt_one.trans_le h.unit)
  have he : dist y (F.position (siteAt F c)) ≤ 4*(d/J) := by
    by_contra! hh
    rw [dist_eq_norm] at hh
    exact hy (by rw [core,Frame.removed,cut_zero hp hh.le,mul_zero])
  have hw := h.depth_eq
  unfold depth at hw
  unfold unitSize
  have ht := norm_le_norm_sub_add y c
  rw [← dist_eq_norm] at ht
  linarith only [dist_triangle y (F.position (siteAt F c)) c,he,
    show dist (F.position (siteAt F c)) c ≤ 1 by rw [dist_comm]; exact h.offset,
    ht,hw,div_le_self hd.le h.unit,hd]

theorem retained :
    core F c d J f ≤ firstField F z (unitSize d) R f₀ := by
  intro y
  by_cases hy : core F c d J f y = 0
  · rw [hy]
    exact (((h.source.blank F (hole R) z).removed F (unitSize d) 0).range _).1
  have ht := h.near _ hy
  have hp : 0 < hole R := by unfold hole; linarith only [h.remote,h.large]
  have hd : 4*hole R ≤ ‖y-F.position z‖ := by
    unfold hole
    unfold unitSize at ht
    have he := norm_le_norm_sub_add (F.position z) y
    rw [h.distance,norm_sub_rev] at he
    linarith only [h.remote,h.large,he,ht]
  rw [firstField,Frame.removed,Frame.position_zero,sub_zero,
    cut_one (zero_lt_one.trans_le h.scale) ht,mul_one,field,Frame.blank,Pi.sub_apply,
    Frame.removed,cut_zero hp hd,mul_zero,sub_zero]
  exact h.intact _

theorem first_le : firstField F z (unitSize d) R f₀ ≤ f₀ := by
  intro y
  exact (mul_le_of_le_one_right ((h.source.blank F (hole R) z).nonneg y)
    (cut_mem (unitSize d) (y-F.position 0)).2).trans (Frame.blank_le h.source.nonneg F _ _ y)

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
