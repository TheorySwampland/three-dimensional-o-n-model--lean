module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Joint.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The truncated source depends only on sites in its translated box, and both boxes lie inside the outer prediction wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}

theorem within (h : Setting F c J L) :
    screen F (L/J) ≤ Count.inner (exp F.t) (L/8) := by
  have e : Window F (L/J) := ⟨h.length,le_trans (by norm_num) h.radius.1,h.smooth⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [e.screen_range.2,h.small.inner.2.2,
    mul_le_mul_of_nonneg_right h.radius.2 (exp_pos F.t).le,h.small.large]

theorem support (h : Setting F c J L) (hf : PositiveSource f B) :
    DependsOn (reduced F.ν (F.weight (F.removed (L/J) 0 f)))
      (box (Count.inner (exp F.t) (L/8)) : Set Site) := by
  have e : Window F (L/J) := ⟨h.length,le_trans (by norm_num) h.radius.1,h.smooth⟩
  exact reduced_support _ (dependsOn_box_mono ((Nat.sub_le _ 1).trans (within h))
    ((e.compact f).weight_support h.smooth.1 (hf.removed F _ _).integrable))

theorem product_support (h : Setting F c J L)
    (hx : DependsOn X (box (Count.inner (exp F.t) (L/8)) : Set Site))
    (hy : DependsOn Y (box (Count.inner (exp F.t) (L/8)) : Set Site)) :
    DependsOn (Y*shift (siteAt F c) X) (box (screen F (10^12*L)) : Set Site) := by
  have ht := h.outer
  have hj := (Count.mem_annulus.mp h.annulus).1
  have hh := (shift_dependsOn hx (siteAt F c)).mono (Finset.coe_subset.mpr
    (Shell.Arm.move_subset hj (show 2048*Count.inner (exp F.t) (L/8) +
      Count.inner (exp F.t) (L/8) ≤ screen F (10^12*L) by omega)))
  have hs := dependsOn_box_mono (show Count.inner (exp F.t) (L/8) ≤ screen F (10^12*L) by omega) hy
  exact fun _ _ e => congrArg₂ (· * ·) (hs e) (hh e)

theorem step (h : Setting F c J L) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hC : 0 < C) (hc : Thermal.Exclusion.Wall.Prediction.Pin C)
    (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box (Count.inner (exp F.t) (L/8)) : Set Site)) :
    let Z := reduced F.ν (F.weight (F.removed (L/J) (siteAt F c) f))
    let X := reduced F.ν (F.weight (F.removed (L/J) 0 (pull F (siteAt F c) f)))
    let i := Count.inner (exp F.t) (L/8)
    let r := screen F (10^12*L)
    DependsOn (Y*Z) (box r : Set Site) ∧
      prediction (Y*Z) r ≤ C^2 * (prediction X i * prediction Y i) := by
  have hu := source hf F (siteAt F c)
  have hb := Frame.covered_weight h.smooth.1 (hu.toCompactSource.removed F (L/J) 0)
  have hs := support h hu
  dsimp only
  rw [move_weight F (siteAt F c),move_reduced hν hb]
  refine ⟨product_support h hs hy,?_⟩
  rw [mul_comm Y]
  exact Source.Flux.two_price hC hc h.small.inner.1 h.outer h.annulus
    (reduced_bounded F.ν hb) hY hs hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Joint
end
