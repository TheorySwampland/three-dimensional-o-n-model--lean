module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Delete the source near the distant site. Restoring it uses a single positive segment whose endpoint has order one even as the site goes to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Middle

variable {U : ℝ}


def base (F : Frame) (z : Site) (f : Point 2 → ℝ) := F.blank (1/100) z f

def bump (F : Frame) (z : Site) (f : Point 2 → ℝ) (R : ℝ) :=
  (dose R)⁻¹ • F.removed (1/100) z f

def moved (F : Frame) (z : Site) (f : Point 2 → ℝ) (R t : ℝ) :=
  affine (base F z f) (bump F z f R) t

theorem start (F : Frame) (z : Site) (f : Point 2 → ℝ) (R : ℝ) :
    moved F z f R 0 = base F z f := by simp [moved,affine]

theorem finish (F : Frame) (z : Site) (f : Point 2 → ℝ) (hr : 0 < R) :
    moved F z f R (dose R) = f := by
  have hd : 0 < dose R := by unfold dose; positivity
  rw [moved,affine,bump,smul_inv_smul₀ hd.ne',base,Frame.blank,sub_add_cancel]

theorem blank (F : Frame) (f : Point 2 → ℝ) (z : Site) (y : Point 2)
    (hy : dist y (F.position z) ≤ 1/100) : base F z f y = 0 := by
  rw [dist_eq_norm] at hy
  simp only [Pi.sub_apply,mul_one,sub_self,base,Frame.blank,Frame.removed,cut_one (by norm_num : (0:ℝ)<1/100) hy]

theorem near (F : Frame) (f : Point 2 → ℝ) (z : Site) (R t : ℝ) (y : Point 2)
    (hy : dist y (F.position z) ≤ 1/100) :
    moved F z f R t y = t*((dose R)⁻¹ * f y) := by
  have he := blank F f z y hy
  rw [dist_eq_norm] at hy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,zero_add,moved,affine,he,bump,Frame.removed,cut_one (by norm_num : (0:ℝ)<1/100) hy]

theorem far (F : Frame) (f : Point 2 → ℝ) (z : Site) (R t : ℝ) (y : Point 2)
    (hy : 4*(1/100) ≤ dist y (F.position z)) : moved F z f R t y = f y := by
  rw [dist_eq_norm] at hy
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_zero,sub_zero,add_zero,moved,affine,bump,base,Frame.blank,Frame.removed,
    cut_zero (by norm_num : (0:ℝ)<1/100) hy]

structure Patch (F : Frame) {B : ℝ} (S : Schedule F.ν B) (z : Site) (f : Point 2 → ℝ)
    (M U b R : ℝ) : Prop where
  source : PositiveSource f B
  thin : Band.Thin M f
  nonneg : 0 ≤ M
  high : M*2^(17/4:ℝ) ≤ B
  mass : F.mass f ≤ U
  unit : U ≤ S.M
  cap : turn S.P U ≤ S.M
  center : Cloud.Regular f (F.position 0) S.σ S.H b
  remote : Cloud.Regular f (F.position z) S.σ (S.H*dose R) b

namespace Patch

variable (h : Patch F S z f M U b R)

include h

theorem local_bound (hz : ‖F.position z‖ = R) (hr : 1 ≤ R)
    (y : Point 2) (hy : dist y (F.position z) ≤ 4*(1/100)) :
    (dose R)⁻¹*f y ≤ B := by
  have hd := norm_le_norm_sub_add (F.position z) y
  rw [← dist_eq_norm,dist_comm,hz] at hd
  have hu : R/2 ≤ 1+‖y‖ := by linarith only [hd,hr,hy]
  have hp := zero_lt_one.trans_le hr
  have hv := rpow_le_rpow_of_nonpos (half_pos hp) hu (by norm_num : -(17/4:ℝ) ≤ 0)
  rw [← div_eq_inv_mul,div_le_iff₀ (by unfold dose; positivity)]
  refine (h.thin y).trans ((mul_le_mul_of_nonneg_left hv h.nonneg).trans ?_)
  rw [div_rpow hp.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    neg_neg,mul_comm (R^(-(17/4:ℝ))),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.high (by positivity)

theorem positive_bump (hz : ‖F.position z‖ = R) (hr : 1 ≤ R) :
    PositiveSource (bump F z f R) B := by
  have hg := h.source.removed F (1/100) z
  have hp : 0 ≤ (dose R)⁻¹ := by unfold dose; positivity
  refine ⟨⟨hg.integrable.smul _,hg.compact.smul_left (f := fun _ => (dose R)⁻¹)⟩,?_⟩
  intro y
  refine ⟨mul_nonneg hp (hg.range y).1,?_⟩
  rcases le_total (dist y (F.position z)) (4*(1/100)) with hy|hy
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.source.range y).1
      (cut_mem (1/100) (y-F.position z)).2) hp).trans (h.local_bound hz hr y hy)
  rw [dist_eq_norm] at hy
  simpa only [Pi.smul_apply,smul_eq_mul,mul_zero,bump,Frame.removed,cut_zero (by norm_num : (0:ℝ)<1/100) hy] using S.field



theorem moved_positive (hz : ‖F.position z‖ = R) (hr : 1 ≤ R)
    (ht : t ∈ Icc (0:ℝ) 1) :
    PositiveSource (moved F z f R t) B := by
  have hf := h.source.blank F (1/100) z
  have hg := h.positive_bump hz hr
  refine ⟨Expansion.compact hf.toCompactSource hg.toCompactSource _,fun y =>
    ⟨add_nonneg (hf.range y).1 (mul_nonneg ht.1 (hg.range y).1),?_⟩⟩
  rcases le_total (dist y (F.position z)) (4*(1/100)) with hy|hy
  · have hu := cut_mem (1/100) (y-F.position z)
    have hi := h.local_bound hz hr y hy
    have hh := mul_le_mul_of_nonneg_right (h.source.range y).2 (sub_nonneg.mpr hu.2)
    have hj := mul_le_mul_of_nonneg_right hi hu.1
    have hk := mul_le_of_le_one_left (hg.range y).1 ht.2
    change base F z f y + t*bump F z f R y ≤ B
    refine (add_le_add le_rfl hk).trans ?_
    simp only [base,Frame.blank,Frame.removed,Pi.sub_apply,bump,Pi.smul_apply,smul_eq_mul]
    linarith only [hh,hj]
  rw [far F f z R t y hy]
  exact (h.source.range y).2

theorem regular (hs : Stage F S z ω a l q x b u v R ε) (ht : t ∈ Icc (0:ℝ) 1)
    (j : Site) (hj : j ∈ ({0,z} : Finset Site)) :
    Cloud.Regular (moved F z f R t) (F.position j) S.σ S.H b := by
  have hh := hs.aperture.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · have hi (y) (hy : dist y (F.position 0) ≤ 34*b) :
        moved F z f R t y = f y := by
      have he := dist_triangle (F.position 0) y (F.position z)
      rw [dist_comm _ y,Frame.position_zero,dist_zero_left,hs.distance] at he
      rw [Frame.position_zero] at hy
      exact far _ _ _ _ _ _ (by linarith only [hs.far,hy,hh,he])
    intro y hy
    rw [hi _ hy,hi _ (by rw [dist_self]; linarith only [hs.aperture.1])]
    exact h.center y hy
  intro y hy
  have hd : 0 < dose R := by
    have hr : 0 < R := by linarith only [hs.far]
    unfold dose
    positivity
  rw [near F f j R t y (by linarith only [hy,hh]),
    near F f j R t _ (by simp),← mul_sub,← mul_sub,abs_mul,abs_of_nonneg ht.1,
    abs_mul,abs_of_pos (inv_pos.mpr hd)]
  refine (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hd.le) (abs_nonneg _)) ht.2).trans ?_
  rw [← div_eq_inv_mul,div_le_iff₀ hd,mul_right_comm]
  exact h.remote y hy

end Patch

end Middle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
