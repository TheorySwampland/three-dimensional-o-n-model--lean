module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import UniqueCFT.Entropy.SweepRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A round patch around a displaced mark has two circular shoulders
at the smaller scale of the endpoint test. The choice of side of the
circle does not affect the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Strong.Edge (coord locate coord_locate dist_coord coord_sq norm_coord band side Sides)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {N : Set ℂ} {c p z y : ℂ} {e s R : ℝ} {u : Circle}

private theorem orient (hp : dist c p = R) : ∃ u : Circle, coord c u p = (R:ℂ)*Complex.I := by
  let v := (p-c)*(-Complex.I)
  let u := direction v
  have hv : ‖v‖ = R := by
    rw [show v = (p-c)*(-Complex.I) from rfl,norm_mul,norm_neg,Complex.norm_I,
      mul_one,← dist_eq_norm,dist_comm,hp]
  have hr : (R:ℂ)*u = v := by rw [← hv]; exact norm_mul_direction _
  have hh : locate c u ((R:ℂ)*Complex.I) = p := by
    rw [locate,← mul_assoc,mul_comm (u:ℂ),hr]
    unfold v
    rw [mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one,add_sub_cancel]
  exact ⟨u,by rw [← hh,coord_locate]⟩

private theorem equation (h : coord c u p = (R:ℂ)*Complex.I) (z : ℂ) :
    dist z p ^ 2 = dist z c ^ 2 - 2*R*(coord c u z).im + R^2 := by
  rw [← dist_coord c u z p,h,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,← coord_sq c u z]
  ring

theorem bounds (he : |e| = 1) (hz : z ∈ band c u s e) :
    |(coord c u z).re| ≤ 18*s ∧ dist z c ≤ 21*s := by
  have ht : 0 ≤ s := by linarith only [hz.1.1,hz.1.2]
  have hi : |(coord c u z).re| ≤ 18*s := by
    rw [← one_mul |(coord c u z).re|,← he,← abs_mul]
    exact abs_le.mpr ⟨by linarith only [hz.1.1,ht],hz.1.2.le⟩
  refine ⟨hi,?_⟩
  rw [← norm_coord c u]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hi,hz.2,ht])

private theorem round_side (ho : coord c u p = (R:ℂ)*Complex.I)
    (hs : 0 < s) (hr : 1000*s ≤ R) (he : |e| = 1) :
    side c u s e p R (-(2*s)) := by
  have hp : 0 < R := by linarith only [hr,hs]
  have hm := mul_le_mul_of_nonneg_right hr hs.le
  constructor
  · intro z hz hy
    rw [← sq_le_sq₀ dist_nonneg hp.le,equation ho]
    rw [neg_neg] at hy
    rw [hy]
    linarith only [hm,pow_le_pow_left₀ dist_nonneg (bounds he hz).2 2,sq_nonneg s]
  intro z _ hy
  rw [← sq_le_sq₀ hp.le dist_nonneg,equation ho,hy]
  linarith only [hm,sq_nonneg s,sq_nonneg (dist z c)]

private theorem slope (ho : coord c u p = (R:ℂ)*Complex.I)
    (hs : 0 < s) (hr : 1000*s ≤ R) (he : |e| = 1)
    (hz : z ∈ band c u s e) (hz' : dist z p = R)
    (hy : y ∈ band c u s e) (hy' : dist y p = R) :
    |(coord c u z).im - (coord c u y).im| ≤ |(coord c u z).re - (coord c u y).re| := by
  let X := coord c u z
  let Y := coord c u y
  have hi : (X.im-Y.im)*(2*R-X.im-Y.im) = (X.re-Y.re)*(X.re+Y.re) := by
    have hx := equation ho z
    have hw := equation ho y
    rw [hz',← coord_sq c u z] at hx
    rw [hy',← coord_sq c u y] at hw
    unfold X Y
    linarith only [hx,hw]
  have hu : |X.re+Y.re| ≤ 36*s := (abs_add_le _ _).trans
    (by unfold X Y; linarith only [(bounds he hz).1,(bounds he hy).1])
  have hl : 36*s ≤ |2*R-X.im-Y.im| := by
    apply le_trans _ (le_abs_self _)
    unfold X Y
    linarith only [hr,hs,(abs_le.mp hz.2).2,(abs_le.mp hy.2).2]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 36*s)
  refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ?_
  rw [← abs_mul,hi,abs_mul]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

theorem round_shoulder (ho : coord c u p = (R:ℂ)*Complex.I) (hs : 0 < s)
    (hr : 1000*s ≤ R) (he : |e| = 1)
    (hg : N ∩ band c u s e = ball p R ∩ band c u s e ∨
      N ∩ band c u s e = (closedBall p R)ᶜ ∩ band c u s e) :
    Nonempty (Strong.Edge.Shoulder N c u s e) :=
  ⟨p,R,by linarith only [hr,hs],hg,.inr (round_side ho hs hr he),
    fun _ hz hz' _ hy hy' => slope ho hs hr he hz hz' hy hy'⟩

theorem round_sides (hs : 0 < s) (hn : IsOpen N) (hr : 1000*s ≤ R) (hp : dist c p = R)
    (hg : N ∩ ball c (24*s) = ball p R ∩ ball c (24*s) ∨
      N ∩ ball c (24*s) = (closedBall p R)ᶜ ∩ ball c (24*s)) :
    ∃ u, Sides N c u s := by
  obtain ⟨u,ho⟩ := orient hp
  have hR : 0 < R := by linarith only [hr,hs]
  have hi (A : Set ℂ) (ha : N ∩ ball c (24*s) = A ∩ ball c (24*s))
      (z : ℂ) (hz : z ∈ ball c (24*s)) : z ∈ N ↔ z ∈ A := by
    have hx := Set.ext_iff.mp ha z
    simpa only [mem_inter_iff,hz,and_true] using hx
  refine ⟨u,hs,hn,?_,?_⟩
  · intro z hz hd
    have hh : z ∈ ball c (24*s) := mem_ball.mpr (by linarith only [hd,hs])
    have hb : dist z p = R := by
      rcases hg with hg|hg
      · have hh' := Strong.Taper.frontier_local isOpen_ball hh (hi _ hg) hz
        rw [frontier_ball _ hR.ne'] at hh'
        exact mem_sphere.mp hh'
      have hh' := Strong.Taper.frontier_local isOpen_ball hh (hi _ hg) hz
      rw [frontier_compl,frontier_closedBall _ hR.ne'] at hh'
      exact mem_sphere.mp hh'
    have he := equation ho z
    rw [hb] at he
    have hy : 0 ≤ (coord c u z).im := nonneg_of_mul_nonneg_right
      (by linarith only [he,sq_nonneg (dist z c)] : 0 ≤ R*(coord c u z).im) hR
    rw [abs_of_nonneg hy]
    apply le_of_mul_le_mul_left _ hR
    linarith only [he,pow_le_pow_left₀ dist_nonneg hd.le 2,mul_le_mul_of_nonneg_right hr hs.le,
      sq_nonneg s]
  intro e he
  refine round_shoulder ho hs hr he ?_
  have ht (A : Set ℂ) (ha : N ∩ ball c (24*s) = A ∩ ball c (24*s)) :
      N ∩ band c u s e = A ∩ band c u s e := by
    ext z
    rw [mem_inter_iff,mem_inter_iff]
    exact and_congr_left fun hz => hi _ ha _ (mem_ball.mpr
      ((bounds he hz).2.trans_lt (by linarith only [hs])))
  exact hg.imp (ht _) (ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
