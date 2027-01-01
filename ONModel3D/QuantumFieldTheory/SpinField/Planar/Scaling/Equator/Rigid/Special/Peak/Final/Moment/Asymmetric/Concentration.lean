module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At large displacement the translated core lies completely outside
the central opening. Its prediction and both residual prices share the
same small factor. -/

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

variable (hd : d = depth c)
include hd

theorem concentrated : Kernel.Joint.bounds F f c A h.r h.J h.T h.E :=
  h.joint F rfl x.fine x.law f x.source A x.source_size c x.decay.size
    ((x.limit.joint.trans x.low).trans_eq hd)

theorem blank : ∀ y, ‖y‖ ≤ hole d → core F c d h.J f y = 0 := by
  intro y hy
  have he : ‖y‖ ≤ d/10^6 := by unfold hole at hy; linarith only [x.wideScale,hy]
  rw [hd] at he ⊢
  exact (x.concentrated hd).1 _ he

theorem intact : core F c d h.J f ≤ F.blank (hole d) 0 f := by
  intro y
  rcases le_or_gt ‖y‖ (4*hole d) with hy|hy
  · have he : ‖y‖ ≤ d/10^6 := by unfold hole at hy; linarith only [x.wideScale,hy]
    have ha : core F c d h.J f y = 0 := by
      rw [hd] at he ⊢
      exact (x.concentrated hd).1 _ he
    rw [ha]
    exact (x.source.blank F _ _).nonneg _
  rw [Frame.blank,Pi.sub_apply,Frame.removed,Frame.position_zero,sub_zero,
    cut_zero (by unfold hole; linarith only [x.wideScale] : 0 < hole d) hy.le,mul_zero,sub_zero]
  exact mul_le_of_le_one_right (x.source.nonneg y) (cut_mem _ _).2

theorem focus (hg : PositiveSource g B) (hle : g ≤ f) (hi : core F c d h.J f ≤ g) :
    Focus F z f g c (scalar F a) d h.J R B S.σ A h.C (fee ε β d)
      (price ε R) h.t h.K h.W := by
  have hk : A ≤ d/h.J := (le_div_iff₀ (zero_lt_one.trans_le h.J_pos)).mpr
    (x.limit.place.trans x.low)
  have hc : Core F z f g c d h.J R B :=
    ⟨x.source,hg,hle,hi,x.central.length,x.fine,hd,by linarith only [x.wideScale],
      h.J_pos,x.distance,x.remote⟩
  have hw : Weak F z f g c d h.J R B S.σ A h.C (fee ε β d) :=
    ⟨hc,x.fixed.ready.time,S.P.free,h.allow,h.cost,x.cap,x.source_size,x.decay,hk,
      x.limit.valid x.low,x.limit.gap x.low,x.limit.band_cost x.low,x.limit.change x.low,
      by rw [hd]; exact (x.concentrated hd).2.1⟩
  refine ⟨hw,?_,x.watch.distant,(x.large_unit hg hle).support,x.watch.final,
    h.passage,h.K_pos,h.W_pos,x.box,x.reachSize⟩
  have he := x.limit.small x.low x.limit.joint x.excess.core
  rw [hd] at he ⊢
  intro X hb hs
  obtain ⟨hs',hp⟩ := (x.concentrated hd).2.2 X hb hs
  have hm : 0 ≤ F.mass (core F c (depth c) h.J f) :=
    integral_nonneg fun _ => (exp_pos _).le
  exact ⟨hs',hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (prediction_nonneg ..)) hm)⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
