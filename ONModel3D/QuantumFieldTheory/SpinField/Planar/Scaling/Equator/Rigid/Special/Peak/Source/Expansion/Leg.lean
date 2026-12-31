module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A calibrated insertion has a scalar mark minus an affine
multiple of a magnetic mark. The scales of the four marks do
not have to agree. The common square of the partition function
removes all divisions in the connected covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource Pricing)
open Source.Insertion (cov)

def Posted (F : Frame) {B : ℝ} (P : Pricing F.ν B) (d : ℝ)
    (p : Site) (Y : Family) (N : ℝ) : Prop :=
  ∃ r ≤ d, F.Ready P r ∧ Mark F P r p Y N

def Leg (F : Frame) {B : ℝ} (P : Pricing F.ν B) (d : ℝ)
    (p : Site) (Y : Family) (N : ℝ) : Prop :=
  ∃ U V : Family, ∃ L H c : ℝ, Posted F P d p U L ∧ Posted F P d p V H ∧
    L + 2 * B * |c| * H ≤ N ∧
    ∀ f, Y f = U f - (c*f (F.position p)) • V f

def measured (F : Frame) (f : Point 2 → ℝ) (Y Z : Family) :=
  cov F f (Y f) (Z f) * F.mass f ^ 2

variable {F : Frame} {f g : Point 2 → ℝ} {B M N C d : ℝ} {P : Pricing F.ν B}
    {Y Z : Family} {p z : Site}

theorem Posted.nonneg (h : Posted F P d p Y N) : 0 ≤ N := by
  obtain ⟨_,_,hr,hy⟩ := h
  exact hy.nonneg hr.smooth

theorem Posted.bounded (h : Posted F P d p Y N) (hf : CompactSource f) :
    IsBoundedObservable (Y f) := by
  obtain ⟨_,_,hr,hy⟩ := h
  exact hy.bounded hr.smooth hf

theorem Posted.series (hy : Posted F P d p Y N) (hz : Posted F P d z Z C)
    (h : Segment F f g B M) (hd : 20*d ≤ dist (F.position p) (F.position z)) :
    Series (8*N*C*M^2) (fun t => measured F (affine f g (t/2)) Y Z) := by
  obtain ⟨r,hr,hr',hx⟩ := hy
  obtain ⟨s,hs,hs',hw⟩ := hz
  refine (hx.connected hw hr' hs' h (by linarith only [hd,hr,hs])).congr fun t ht => ?_
  have ht' : |t/2| ≤ 1 := by rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]; linarith only [ht]
  have hp := h.positive _ ht'
  let b := affine f g (t/2)
  have hm : 0 < F.mass b := zero_lt_one.trans_le
    (Frame.mass_one h.free h.smooth hp.toCompactSource hp.nonneg)
  change raw F b (Y b * Z b) * F.mass b - raw F b (Y b) * raw F b (Z b) =
    (raw F b (Y b * Z b) / F.mass b - raw F b (Y b) / F.mass b *
      (raw F b (Z b) / F.mass b)) * F.mass b ^ 2
  field_simp

theorem Segment.factor (h : Segment F f g B M) {j : ℝ → ℝ} (hj : Series N j)
    (c : ℝ) (p : Point 2) :
    Series (2 * B * |c| * N) (fun t => (c * affine f g (t/2) p) * j t) := by
  have hl := (h.positive 1 abs_one.le).range p
  have hu := (h.positive (-1) (by simp)).range p
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,neg_one_mul,mem_Icc] at hl hu
  have hf : |f p| ≤ B := abs_le.mpr (by constructor <;> linarith)
  have hg : |g p/2| ≤ B := abs_le.mpr (by constructor <;> linarith)
  refine ((hj.affine (f p) (g p/2)).scale c).mono ?_ |>.congr (fun t _ => ?_)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hj.nonneg
    rw [mul_comm _ |c|]
    exact mul_le_mul_of_nonneg_left (by linarith only [hf,hg]) (abs_nonneg _)
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Leg.series (hy : Leg F P d p Y N) (hz : Leg F P d z Z C)
    (h : Segment F f g B M) (hd : 20*d ≤ dist (F.position p) (F.position z)) :
    Series (8*N*C*M^2) (fun t => measured F (affine f g (t/2)) Y Z) := by
  obtain ⟨U,V,L,H,c,hu,hv,hl,he⟩ := hy
  obtain ⟨W,T,Q,R,e,hw,ht,hq,hj⟩ := hz
  have h₁ := (hu.series hw h hd).sub (h.factor (hu.series ht h hd) e (F.position z))
  have h₂ := (hv.series hw h hd).sub (h.factor (hv.series ht h hd) e (F.position z))
  have h₃ := h₁.sub (h.factor h₂ c (F.position p))
  have hb : 0 ≤ B := ((h.positive _ abs_one.le).range 0).1.trans
    ((h.positive _ abs_one.le).range 0).2
  refine (h₃.mono ?_).congr fun t _ => ?_
  · have hx := hu.nonneg
    have hx' := hv.nonneg
    have hs := hw.nonneg
    have hs' := ht.nonneg
    have hn := (show 0 ≤ L + 2*B * |c| * H by positivity).trans hl
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8)) hq
        (by positivity) (by positivity)) (sq_nonneg M))
    ring
  have hk := compact h.base h.direction (t/2)
  simp only [measured,he,hj]
  rw [Cloud.cov_difference (Frame.covered_weight h.smooth hk) (hu.bounded hk) (hw.bounded hk)
    (hv.bounded hk) (ht.bounded hk)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
