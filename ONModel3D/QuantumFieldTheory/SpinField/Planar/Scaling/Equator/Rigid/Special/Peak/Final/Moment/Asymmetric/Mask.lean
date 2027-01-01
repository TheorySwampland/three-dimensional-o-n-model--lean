module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both the near restoration error and the bare scalar are now
enclosed at the working unit. This is the input to the two outer transfers. -/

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

theorem bare :
    Enclosed F (unitSize d) z R (F.blank (hole d) 0 f) (scalar F a) (β*price ε d) := by
  intro k hk
  let G := F.removed k 0 (field F R z (F.blank (hole d) 0 f))
  have hg : PositiveSource G B :=
    (((x.source.blank F (hole d) 0).blank F (hole R) z).removed F k 0)
  let Q : Price.Hole :=
    ⟨0,index F d,scalar F a,x.localGuard.1,x.localGuard.2.1,x.localGuard.2.2.1⟩
  have ht : 1 ≤ hole d := by unfold hole; linarith only [x.wideScale]
  have hw : Center.Window F (hole d) := ⟨x.central.length,ht,x.fine⟩
  have hq := fits hw.tolerance (zero_lt_one.trans_le ht) Q rfl
  obtain ⟨I,hi⟩ := F.covers_compact hg.compact
  have hp := clear hq rfl hi (x.blank_aux k)
  have hs : ∀ z ∈ Q.guard, F.site G z = 0 :=
    fun _ hv => hp.site_support x.fine.1 _ (fun hh => (Finset.mem_sdiff.mp hh).2 hv)
  have hb := S.P.wall.alone Q (hq.inside x.fine.1) (Frame.site_nonneg x.fine.1 hg.nonneg) hs
  have he : Q.value = scalar F a := shift_zero _
  rw [he] at hb
  have hv : Q.charge ≤ price ε d := x.localMark.final
  exact (hb.extend (F.region_mono 0 (by unfold hole unitSize; linarith only [x.wideScale]))).mono
    (mul_le_mul x.limit.mask hv (prediction_nonneg ..) x.limit.pos.le)

theorem restored (hd : d = depth c) :
    Paid (F.region 0 (d/10^7)) (F.site f)
      (leg F a u 0 f ω - masked F a d 0 f) (β*H*result ε d) := by
  have he : Fee.Dose F f 0 d (dose A d) S.σ := by
    rw [hd]
    exact near_dose x.decay x.source_size (x.limit.dose.trans (x.low.trans_eq hd))
  exact x.replace x.source (by linarith only [x.wideScale]) x.long he x.origin x.left

theorem enclosed (hd : d = depth c) :
    Enclosed F (unitSize d) z R f (leg F a u 0 f ω - masked F a d 0 f)
      (β*H*result ε d) := by
  intro k hk
  have ht := x.fixed.ready.positive.trans_le x.left.1
  have hu : 4*u ≤ 1 := by
    linarith only [x.left.2,x.opening.small,x.small_sensor,ht]
  have hh := x.replace ((x.source.blank F (hole R) z).removed F k 0)
    (by linarith only [x.wideScale]) x.long (x.local_dose hd hk) x.origin x.left
  have he := Fee.fixed (f := f) (ω := ω) (a := a)
    (by linarith only [x.sizeR] : 10^8 ≤ R) x.distance (x.scaled.trans hk) ht hu false
  change leg F a u 0 (F.removed k 0 (field F R z f)) ω = leg F a u 0 f ω at he
  rw [← he,← x.local_fixed hk]
  exact hh.extend (F.region_mono 0 (by unfold unitSize; linarith only [x.wideScale]))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
