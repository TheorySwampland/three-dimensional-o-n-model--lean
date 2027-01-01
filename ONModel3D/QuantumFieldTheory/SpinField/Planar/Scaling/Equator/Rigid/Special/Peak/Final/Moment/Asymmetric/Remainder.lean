module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The compact remainder fits behind the same wall as the core.
Its absolute charge is the volume of the unit times the weak height. -/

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

def remnant (F : Frame) (z : Site) (f f₀ : Point 2 → ℝ) (c : Point 2) (d J R : ℝ) :=
  firstField F z (unitSize d) R f₀ - core F c d J f

def wall (F : Frame) (d : ℝ) := box (Center.screen F (unitSize d)-1)

namespace Core

variable (h : Core F z f f₀ c d J R M)
include h

theorem base : PositiveSource (core F c d J f) M := h.original.removed F _ _

theorem first : PositiveSource (firstField F z (unitSize d) R f₀) M :=
  (h.source.blank F (hole R) z).removed F _ _

theorem cover : F.CoversField (core F c d J f) (wall F d) := by
  intro y hy
  have hh := (h.base.nonneg y).lt_of_ne (Ne.symm hy)
  exact h.setting.compact (field F R z f₀) y (hh.trans_le (h.retained y)).ne'

theorem gap : PositiveSource (remnant F z f f₀ c d J R) M :=
  ⟨h.first.toCompactSource.sub h.base.toCompactSource,fun y =>
    ⟨sub_nonneg.mpr (h.retained y),(sub_le_self _ (h.base.nonneg y)).trans (h.first.range y).2⟩⟩

theorem first_nonzero {y : Point 2} (hy : remnant F z f f₀ c d J R y ≠ 0) :
    firstField F z (unitSize d) R f₀ y ≠ 0 :=
  ((h.gap.nonneg y).lt_of_ne (Ne.symm hy)).trans_le
    (sub_le_self _ (h.base.nonneg y)) |>.ne'

theorem residual_cover : F.CoversField (remnant F z f f₀ c d J R) (wall F d) :=
  fun y hy => h.setting.compact _ y (h.first_nonzero hy)

theorem inside : F.region 0 (hole d) ⊆ wall F d := by
  rw [Frame.origin_region]
  apply Cut.box_subset
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_sub (by have := h.setting.positive; omega),Nat.cast_one]
  have he := h.setting.screen_range.1
  have hh := h.setting.large
  refine le_trans ?_ (sub_le_sub he (le_refl (1:ℝ)))
  unfold unitSize at hh ⊢
  unfold hole
  linarith only [hh]

theorem extent (y : Point 2) (hy : remnant F z f f₀ c d J R y ≠ 0) :
    dist y (F.position 0) ≤ 8*unitSize d := by
  rw [Frame.position_zero,dist_zero_right]
  by_contra! he
  apply h.first_nonzero hy
  rw [firstField,Frame.removed,Frame.position_zero,sub_zero,cut_zero
    (zero_lt_one.trans_le h.scale) (by linarith only [h.scale,he]),mul_zero]

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
