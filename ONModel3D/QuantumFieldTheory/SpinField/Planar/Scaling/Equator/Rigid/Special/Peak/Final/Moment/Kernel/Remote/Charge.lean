module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One hole suffices for each radial increment because the full source vanishes on the observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote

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
open Separated (Sparse Thin)
open Source.Expansion renaming raw → rawValue
variable {u v δ T U t : ℝ}

structure Observer (F : Frame) (R : ℝ) (X : Observable) : Prop where
  room : Center.Window F R
  scalar : IsScalarProbe X
  support : DependsOn X (box (Count.inner (exp F.t) R) : Set Site)
  centered : (∫ η, X η ∂F.ν.toMeasure) = 0

variable (h : Observer F R X)
include h

theorem Observer.large : 5 ≤ Count.inner (exp F.t) R := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [h.room.large,h.room.inner.2.2]

def Observer.guard : Price.Hole := ⟨0,Count.inner (exp F.t) R,X,h.large,h.scalar.bounded,h.support⟩

theorem Observer.fits : F.Fits h.guard R :=
  Band.fits h.room.tolerance (zero_lt_one.trans_le h.room.scale) h.guard rfl

theorem Observer.empty (he : ∀ y, ‖y‖ ≤ R → f y = 0) (y : Point 2) (hy : f y ≠ 0)
    (i : Site) (hi : i ∈ h.guard.guard) : F.ρ + exp (-F.t) < dist (F.position i) y := by
  have hh := h.fits.close hi
  change dist (F.position i) (F.position 0) + _ ≤ _ at hh
  rw [Frame.position_zero] at hh
  by_contra! hv
  refine hy (he y ?_)
  rw [← dist_zero_right]
  linarith only [dist_triangle_left y 0 (F.position i),hv,hh]

theorem Observer.charge (hs : Sparse F j A B D f) (he : ∀ y, ‖y‖ ≤ R → f y = 0)
    (hc : Price.Rate C) (hu : A ≤ u) (hv : v ∈ Icc u (2*u)) :
    ∃ I : Finset Site, Paid I (F.site (F.removed u j f)) (X * Separated.extra F j f u v)
      (C * prediction X (Count.inner (exp F.t) R) * (D*A)*u^(-5/4:ℝ)) := by
  have hp := (zero_lt_one.trans_le hs.amp).trans_le hu
  have hg := hs.source.band F j hp hv.1
  obtain ⟨I,hi⟩ := F.covers_compact hg.compact
  let S := h.guard.guard ∪ I
  have hh : F.CoversField (F.band u v j f) (S \ h.guard.guard) := by
    intro x hx i hi'
    have h₀ : f x ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hg.nonneg x) (Ne.symm hx))
      (Band.upper hs.source F j u v x)).ne'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hi x hx i hi'),
      fun hq => hi'.not_gt (h.empty he x h₀ i hq)⟩
  have hz : ∀ i ∈ h.guard.guard, F.site (F.removed u j f) i = 0 := by
    intro i hq
    refine Frame.site_eq_zero hs.smooth.1 fun y hy => ?_
    have h₀ : f y = 0 := Classical.byContradiction fun hh => hy.not_gt (h.empty he y hh i hq)
    rw [Frame.removed,h₀,zero_mul]
  have hX : IsBoundedObservable (Separated.extra F j f u v) :=
    (Frame.covered_weight hs.smooth.1 hg.toCompactSource).sub (.of_continuous continuous_const)
  have ht : DependsOn (Separated.extra F j f u v) (↑(S \ h.guard.guard) : Set Site) :=
    fun _ _ eq => congrArg (fun x => x-1) (hh.weight_support hs.smooth.1 hg.integrable eq)
  have hh' := hc.paid h.guard (I := S) Finset.subset_union_left
    (Frame.site_nonneg hs.smooth.1 (hs.source.removed F u j).nonneg) hz hX ht
    (fun Ω hΩ => hs.patch hu hv _
      (hh.mono (Finset.sdiff_subset_sdiff hΩ h.guard.core_subset)))
  have hx : h.guard.value = X := by
    funext σ
    exact congrArg X (funext fun i => congrArg σ (zero_add i))
  rw [hx,← mul_assoc _ (D*A)] at hh'
  exact ⟨S,hh'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
