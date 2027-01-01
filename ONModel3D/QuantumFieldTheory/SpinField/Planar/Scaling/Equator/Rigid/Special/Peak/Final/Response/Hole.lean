module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Empty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Evaluate the single and double holes after blanking both
source directions. -/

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

open Expansion (affine_blank remove remove_two avoids apart)

theorem cut_single (h : Patch F P f g M) {q : Hole} (hr : F.Ready P r)
    (hq : F.Fits q r) :
    let H := P.A * q.charge * turn P M
    Series (H+H) (fun t => Expansion.raw F (affine f g t)
      (F.mask r q.x (affine f g t) q.value)) := by
  have hg := h.blank r q.x
  have ht := (empty_probe F P).cut hg (avoids hq hr.positive _ _) (by simp)
  rw [mul_one,mul_one] at ht
  refine (ht.series h.smooth hg.base.toCompactSource hg.direction.toCompactSource
    q.value_bounded).congr fun t _ => ?_
  rw [affine_blank,remove h.smooth (compact h.base.toCompactSource h.direction.toCompactSource t)]

theorem cut_joint (h : Patch F P f g M) {q b : Hole} (hr : F.Ready P r)
    (hs : F.Ready P t) (hq : F.Fits q r) (hb : F.Fits b t)
    (hd : 10*(r+t) ≤ dist (F.position q.x) (F.position b.x)) :
    let H := P.A * q.charge * (P.A * b.charge) * turn P M
    Series (H+H) (fun a => Expansion.raw F (affine f g a)
      (F.mask r q.x (affine f g a) q.value * F.mask t b.x (affine f g a) b.value)) := by
  have h₁ := hs.large.trans
    (mul_le_mul_of_nonneg_right (hs.radius.trans hs.room) (exp_pos _).le)
  have he := (apart hq h.smooth hd h₁ hr.positive).symm.mono_right (hb.inside h.smooth)
  have hg := (h.blank r q.x).blank t b.x
  have ht := hg.test (q := ![q,b]) (s := Finset.univ)
    (by intro i _; fin_cases i
        · exact (avoids hq hr.positive _ _).blank _ _
        · exact avoids hb hs.positive _ _)
    (by intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp [he,he.symm] at hij ⊢)
  rw [show bundle ![q,b] Finset.univ 1 = q.value*b.value by
    funext σ; simp [bundle,Fin.prod_univ_two]] at ht
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  refine (ht.series h.smooth hg.base.toCompactSource hg.direction.toCompactSource
    (q.value_bounded.mul b.value_bounded)).congr fun a _ => ?_
  rw [affine_blank,affine_blank,remove_two h.smooth
    (compact h.base.toCompactSource h.direction.toCompactSource a)
    hr.positive hs.positive (by linarith only [hr.positive,hs.positive,hd])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
