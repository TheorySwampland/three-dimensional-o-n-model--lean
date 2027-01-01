module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the unmasked connected response by the square of
the original field mass, exactly as for the cut response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)


variable {X Y : Family} {j : Site}
open Expansion (measured compact)

theorem Patch.normalize (h : Patch F P f g M) (hm : M = F.mass f)
    {Z : ℝ → ℝ} (hz : Series (K * (turn P M)^2) Z) :
    Series (K * P.C^2) (fun t => Z t / (F.mass f)^2) := by
  have hp := zero_lt_one.trans_le
    (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  refine ((hz.scale ((F.mass f)^2)⁻¹).mono ?_).congr (fun t _ => by rw [div_eq_inv_mul])
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp _)),turn,hm]
  exact le_of_eq (by field_simp)

theorem Patch.square_normalized (h : Patch F P f g M) (hm : M = F.mass f) :
    Series (4*P.C^2) (fun t => F.mass (affine f g (t/2))^2 / (F.mass f)^2) := by
  apply h.normalize hm
  refine ((h.mass.product h.mass).mono (le_of_eq (by ring))).congr fun t _ => ?_
  rw [sq]

theorem leg_series (h : Patch F P f g M) (hx : Leg F P d j X N)
    (hy : Leg F P d z Y C)
    (hd : 20*d ≤ dist (F.position j) (F.position z)) :
    Series (8*N*C*(turn P M)^2) (fun t => Expansion.measured F (affine f g (t/2)) X Y) := by
  obtain ⟨U,V,L,H,c,hu,hv,hl,he⟩ := hx
  obtain ⟨W,T,Q,R,e,hw,ht,hq,hj⟩ := hy
  have hp {X : Family} {a : ℝ} (ha : Posted F P d j X a) :=
    (measured_series h ha hw hd).sub (h.factor (measured_series h ha ht hd) e (F.position z))
  have hb := (h.base.range 0).1.trans (h.base.range 0).2
  refine (((hp hu).sub (h.factor (hp hv) c (F.position j))).mono ?_).congr fun t _ => ?_
  · have ha := hu.nonneg
    have hf := hv.nonneg
    have hc := hw.nonneg
    have hg := ht.nonneg
    have hn := (show 0 ≤ L + 2*B * |c| * H by positivity).trans hl
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8)) hq
        (by positivity) (by positivity)) (sq_nonneg _))
    ring
  have hk := compact h.base.toCompactSource h.direction.toCompactSource (t/2)
  simp only [Expansion.measured,he,hj]
  rw [Cloud.cov_difference (Frame.covered_weight h.smooth hk) (hu.bounded hk)
    (hw.bounded hk) (hv.bounded hk) (ht.bounded hk)]
  ring

theorem Patch.weighted_normalized (h : Line F S a l q x b u v z f 0 ω)
    (hw : Patch F S.P f g S.M) (hm : S.M = F.mass f) (V : ℝ) :
    Series ((8*S.high^2*l^(-(14:ℝ))+4*|V|)*S.P.C^2)
      (fun t => Expansion.weighted F a u v z f g ω V t / (F.mass f)^2) := by
  apply Patch.normalize hw hm
  have hs := leg_series hw (h.original (by simp) h.left)
    (h.original (by simp) h.right) h.distance
  have he := hs.sub ((hw.mass.product hw.mass).scale V)
  refine (he.mono ?_).congr fun t _ => ?_
  · rw [show l^(-(14:ℝ)) = (l^(-(7:ℝ)))^2 by
      rw [← rpow_mul_natCast h.ready.positive.le]; norm_num]
    exact le_of_eq (by ring)
  rw [Expansion.weighted,Expansion.response,Cloud.pair_leg,sub_mul,Expansion.measured,sq (F.mass _)]
  rfl

theorem weighted_normalized (h : Line F S a l q x b u v z f 0 ω)
    (hw : Window F S.P f g S.M) (hm : S.M = F.mass f) (V : ℝ) :
    Series ((8*S.high^2*l^(-(14:ℝ))+4*|V|)*S.P.C^2)
      (fun t => Expansion.weighted F a u v z f g ω V t / (F.mass f)^2) :=
  hw.patch.weighted_normalized h hm V

theorem Patch.adjusted_normalized (h : Line F S a l q x b u v z f 0 ω)
    (hw : Patch F S.P f g S.M) (hr : r ∈ Icc l b) (hm : S.M = F.mass f) (V : ℝ) :
    Series ((8*S.high^2*r^(-(14:ℝ))+4*|V|)*S.P.C^2)
      (fun t => Expansion.adjusted F a u v z f g ω V r t / (F.mass f)^2) := by
  apply hw.normalize hm
  have hs := leg_series hw (h.modified (by simp) h.left hr)
    (h.modified (by simp) h.right hr) h.distance
  have he := hs.sub ((hw.mass.product hw.mass).scale V)
  refine (he.mono ?_).congr fun t _ => ?_
  · rw [show r^(-(14:ℝ)) = (r^(-(7:ℝ)))^2 by
      rw [← rpow_mul_natCast (h.ready.positive.trans_le hr.1).le]; norm_num]
    exact le_of_eq (by ring)
  rw [Expansion.adjusted,sq (F.mass _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
