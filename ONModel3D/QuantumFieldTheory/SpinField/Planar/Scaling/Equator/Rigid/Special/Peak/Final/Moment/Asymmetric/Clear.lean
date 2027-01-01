module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the guard from the graph carrying the residual field.
The price of a remote exponential can then be multiplied by the bare
central prediction. -/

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

theorem clear {Q : Price.Hole} {I : Finset Site}
    (hq : F.Fits Q u) (hx : Q.x = 0)
    (hf : F.CoversField f I) (he : ∀ y, ‖y‖ ≤ u → f y = 0) :
    F.CoversField f (I \ Q.guard) := by
  intro x hh z hz
  refine Finset.mem_sdiff.mpr ⟨hf x hh z hz,fun hg => hh (he x ?_)⟩
  have ht := hq.close hg
  rw [hx,Frame.position_zero,dist_zero_right] at ht
  have hs := norm_le_norm_sub_add x (F.position z)
  rw [← dist_eq_norm,dist_comm] at hs
  linarith only [ht,hs,hz]

theorem clear_price {I : Finset Site}
    (hρ : 0 < F.ρ) (hp : Price.Rate U) (hu : 0 < u) (hl : F.ρ + exp (-F.t) ≤ u/2)
    (hx : Guard F u X T) (hi : F.region 0 u ⊆ I)
    (hg : PositiveSource g M) (hG : F.CoversField g I) (hz : ∀ y, ‖y‖ ≤ u → g y = 0)
    (hf : CompactSource f) (hF : F.CoversField f I) (he : ∀ y, ‖y‖ ≤ u → f y = 0)
    (hh : ∀ D, F.CoversField f D → Price.mean D (F.site g)
      (fun η => |F.weight f η-1|) ≤ H) :
    Paid I (F.site g) (X*(F.weight f-1)) (U*prediction X (Count.inner (exp F.t) u)*H) := by
  let Q : Price.Hole := ⟨0,Count.inner (exp F.t) u,X,hx.1,hx.2.1,hx.2.2.1⟩
  have hq := fits hl hu Q rfl
  have hg' := clear hq (show Q.x = 0 from rfl) hG hz
  have hf' := clear hq (show Q.x = 0 from rfl) hF he
  have hs : ∀ z ∈ Q.guard, F.site g z = 0 := fun z h =>
    hg'.site_support hρ z (fun h' => (Finset.mem_sdiff.mp h').2 h)
  have hw := (Frame.covered_weight hρ hf).sub
    (show IsBoundedObservable (1:Observable) from .of_continuous continuous_const)
  have hb := hp.paid Q ((hq.inside hρ).trans hi) (Frame.site_nonneg hρ hg.nonneg) hs hw
    (fun _ _ h => congrArg (· - 1) (hf'.weight_support hρ hf.integrable h))
    (fun D hD => hh _ (hf'.mono (Finset.sdiff_subset_sdiff hD Q.core_subset)))
  have heq : Q.value = X := shift_zero X
  rw [heq] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
