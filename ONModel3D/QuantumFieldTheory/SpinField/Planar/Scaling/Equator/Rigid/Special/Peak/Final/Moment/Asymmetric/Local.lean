module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every central truncation at or beyond the working unit agrees
with the original field throughout the opening of the near mark. -/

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

theorem same (hk : unitSize d ≤ k) (y : Point 2) (hy : ‖y‖ ≤ d) :
    F.removed k 0 (field F R z f) y = f y := by
  have hi : 4*hole R ≤ ‖y-F.position z‖ := by
    have he := norm_le_norm_sub_add (F.position z) y
    rw [norm_sub_rev,x.distance] at he
    unfold hole
    linarith only [x.remote,x.wideScale,he,hy]
  have hu : d ≤ k := by unfold unitSize at hk; linarith only [hk,x.wideScale]
  rw [Frame.removed,Frame.position_zero,sub_zero,cut_one (zero_lt_one.trans_le (x.scaled.trans hk))
    (hy.trans hu),mul_one,field,Frame.blank,Pi.sub_apply,Frame.removed,
    cut_zero (by unfold hole; linarith only [x.sizeR] : 0 < hole R) hi,mul_zero,sub_zero]

theorem blank_aux (k : ℝ) (y : Point 2) (hy : ‖y‖ ≤ hole d) :
    F.removed k 0 (field F R z (F.blank (hole d) 0 f)) y = 0 := by
  have hi : F.blank (hole d) 0 f y = 0 := by
    rw [Frame.blank,Pi.sub_apply,Frame.removed,Frame.position_zero,sub_zero,
      cut_one (by unfold hole; linarith only [x.wideScale] : 0 < hole d) hy,mul_one,sub_self]
  rw [Frame.removed,field,Frame.blank,Pi.sub_apply,Frame.removed,hi,zero_mul,sub_zero,zero_mul]

theorem local_fixed (hk : unitSize d ≤ k) :
    masked F a d 0 (F.removed k 0 (field F R z f)) = masked F a d 0 f := by
  have he : F.removed (hole d) 0 (F.removed k 0 (field F R z f)) =
      F.removed (hole d) 0 f := by
    funext y
    change F.removed k 0 (field F R z f) y * cut (hole d) (y-F.position 0) = f y * cut (hole d) (y-F.position 0)
    rcases le_or_gt ‖y‖ d with hy|hy
    · exact congrArg (· * _) (x.same hk y hy)
    rw [Frame.position_zero,sub_zero,cut_zero (by unfold hole; linarith only [x.wideScale] :
        0 < hole d) (by unfold hole; linarith only [x.wideScale,hy]),mul_zero,mul_zero]
  rw [masked,masked,Frame.mask,Frame.mask,he]

theorem local_dose (hd : d = depth c) (hk : unitSize d ≤ k) :
    Fee.Dose F (F.removed k 0 (field F R z f)) 0 d (dose A d) S.σ := by
  have he : Fee.Dose F f 0 d (dose A d) S.σ := by
    rw [hd]
    exact near_dose x.decay x.source_size (x.limit.dose.trans (x.low.trans_eq hd))
  refine ⟨he.interval,he.volume,fun y hy => ?_,fun y hy => ?_⟩
  · have hh := hy
    rw [Frame.position_zero,dist_zero_right] at hh
    rw [x.same hk y (by linarith only [hh,x.wideScale])]
    exact he.field y hy
  have hh := hy
  rw [Frame.position_zero,dist_zero_right] at hh
  rw [x.same hk y (hh.trans x.size),x.same hk _ (by rw [Frame.position_zero,norm_zero]; linarith only [x.wideScale])]
  exact he.slope y hy

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
