module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central primitive is read on its two physical walls and on
the guard used for restoring the opening. -/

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

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem localMark : Watch F a d ε := (x.observer le_rfl x.long).watch

theorem localGuard : Guard F (hole d) (scalar F a) (d^(2*ε)) :=
  x.localMark.guard _ ⟨by unfold hole; linarith only [x.wideScale],le_rfl⟩

theorem central : Center.Window F (unitSize d) :=
  ⟨by linarith only [x.start],x.scaled,x.fine⟩

theorem observation : Observation F d (scalar F a) (price ε d) := by
  have hd := x.wideScale
  have hs := x.localGuard.2.2.1
  have h₁ : Count.inner (exp F.t) (hole d) ≤ B₀ F d := by
    unfold B₀ Count.inner hole
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [hd]) (exp_pos _).le)
  have h₂ : B₀ F d ≤ B₁ F d := by
    have he : B₀ F d ≤ Count.inner (exp F.t) (unitSize d) := by
      unfold B₀ Count.inner unitSize
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [hd]) (exp_pos _).le)
    unfold B₁ Center.screen
    exact he.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hx := dependsOn_box_mono h₁ hs
  refine ⟨⟨x.localGuard.2.1,⟨_,hx⟩,x.localMark.distant.invariant⟩,hx,
    dependsOn_box_mono h₂ hx,?_,?_⟩
  · exact (x.observer le_rfl x.long).endpoint (u := d/8/64)
      ⟨by linarith only [hd],by linarith only [hd]⟩ (by linarith only [hd])
  let y := (B₁ F d:ℝ)/exp F.t
  have hy : y ∈ Icc (32*unitSize d) (64*unitSize d) :=
    ⟨(le_div_iff₀ (exp_pos _)).mpr x.central.screen_range.1,
     (div_le_iff₀ (exp_pos _)).mpr x.central.screen_range.2⟩
  have ht := hy.1
  have hu := hy.2
  unfold unitSize at ht hu
  have ho := x.observer (r := 10^16*d) (by linarith only [hd]) x.remote
  have he := ho.endpoint (u := y) ⟨by linarith only [ht,hd],by linarith only [hu,hd]⟩
    (by linarith only [ht,hd])
  rw [show y * exp F.t = (B₁ F d:ℝ) from div_mul_cancel₀ _ (exp_pos _).ne',Nat.floor_natCast] at he
  exact he.trans (rpow_le_rpow_of_nonpos (zero_lt_one.trans_le x.size)
    (by linarith only [hd]) (by linarith only [x.excess.small.2]))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
