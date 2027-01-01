module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Post
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two guarded terms in a corrected reading share the same coefficient budget on the whole unit disk, even when the auxiliary trial is not positive. -/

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
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Expansion (Family measured connected compact)
variable {X Y : Family} {j : Site}

theorem Post.measured (hx : Post F P d j X N) (hy : Post F P d z Y C)
    (h : Window F P f g M) (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (8*N*C*(turn P M)^2) (fun t => Expansion.measured F (affine f g (t/2)) X Y) := by
  refine (hx.series hy h hd).congr fun t _ => ?_
  let b := affine f g (t/2)
  have hm : 0 < F.mass b := Source.Insertion.mass_pos (Frame.covered_weight h.smooth
    (compact h.base.toCompactSource h.direction.toCompactSource (t/2)))
  change Expansion.raw F b (X b * Y b) * F.mass b - Expansion.raw F b (X b) * Expansion.raw F b (Y b) =
    (Expansion.raw F b (X b * Y b) / F.mass b - Expansion.raw F b (X b) / F.mass b *
      (Expansion.raw F b (Y b) / F.mass b)) * F.mass b ^ 2
  field_simp

theorem Window.factor (h : Window F P f g M) {j : ℝ → ℝ} (hj : Series N j)
    (c : ℝ) (p : Point 2) :
    Series (2 * B * |c| * N) (fun t => (c * affine f g (t/2) p) * j t) := by
  refine ((hj.affine (f p) (g p/2)).scale c).mono ?_ |>.congr (fun t _ => ?_)
  · rw [← mul_assoc,mul_comm (2*B)]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hj.nonneg
    rw [abs_of_nonneg (h.base.range p).1,abs_of_nonneg (div_nonneg (h.direction.range p).1 (by norm_num))]
    linarith only [(h.base.range p).2,(h.direction.range p).1,(h.direction.range p).2]
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

structure Pole (F : Frame) {B : ℝ} (P : Pricing F.ν B) (d : ℝ)
    (p : Site) (X : Family) (N : ℝ) : Prop where
  read : ∃ U V : Family, ∃ L H c : ℝ, Post F P d p U L ∧ Post F P d p V H ∧
    L+2*B*|c| * H ≤ N ∧ ∀ f, X f = U f - (c*f (F.position p)) • V f

theorem Pole.series (hx : Pole F P d j X N) (hy : Pole F P d z Y C)
    (h : Window F P f g M) (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (8*N*C*(turn P M)^2) (fun t => Expansion.measured F (affine f g (t/2)) X Y) := by
  obtain ⟨U,V,L,H,c,hu,hv,hl,he⟩ := hx.read
  obtain ⟨W,T,Q,R,e,hw,ht,hq,hj⟩ := hy.read
  have hp {Y : Family} {a : ℝ} (ha : Post F P d j Y a) :=
    (ha.measured hw h hd).sub (h.factor (ha.measured ht h hd) e (F.position z))
  have hb := (h.base.range 0).1.trans (h.base.range 0).2
  refine (((hp hu).sub (h.factor (hp hv) c (F.position j))).mono ?_).congr fun t _ => ?_
  · have hx := hu.posted.nonneg
    have hx' := hv.posted.nonneg
    have hs := hw.posted.nonneg
    have hs' := ht.posted.nonneg
    have hn := (show 0 ≤ L + 2*B * |c| * H by positivity).trans hl
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8)) hq
        (by positivity) (by positivity)) (sq_nonneg _))
    ring
  have hk := compact h.base.toCompactSource h.direction.toCompactSource (t/2)
  simp only [Expansion.measured,he,hj]
  rw [Cloud.cov_difference (Frame.covered_weight h.smooth hk) (hu.posted.bounded hk)
    (hw.posted.bounded hk) (hv.posted.bounded hk) (ht.posted.bounded hk)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
