module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The far-centre estimate is needed only where the
lattice cutoff is nonzero. A recentered sensor is supported
within one unit of the opposite point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

open Equator.Quiet.Profile.Insertion (cut_mem cut_zero cut_one)

theorem optical_bound (hb : Optics.Constants F.ν B) (ht : 0 ≤ t) (hs : 0 < s)
    (w : Window) (c y : Point 2) :
    |optical F w t s c y| ≤ B^3 := by
  have hp : 0 ≤ Single.length t s c y :=
    add_nonneg ht (log_nonneg (le_add_of_nonneg_right (Q_nonneg hs.le _)))
  have he : (1+‖(0:Point 2)‖)^2 ≤ 1*exp (Single.length t s c y) := by
    simpa using one_le_exp hp
  have hm := Optics.field_bound F w t s c c y
  have hh : |Single.field F w t s c y| ≤ B^2 := by
    rw [abs_of_nonneg (show 0 ≤ Single.field F w t s c y from hm.1)]
    exact hm.2.trans (by simpa using hb.price.gain_le le_rfl he F.t)
  rw [optical,drive,abs_mul,abs_neg]
  exact (mul_le_mul (hb.slope _) hh (abs_nonneg _) (zero_le_one.trans hb.price.1)).trans_eq (by ring)

theorem visible (hF : 0 ≤ F.t) (hL : 1 ≤ w.L) (h : Phase.test F w.L c ≠ 0) :
    ‖c‖ ≤ 16*w.L := by
  have hi : ‖F.position (Phase.index F c)‖ < 4*w.L :=
    lt_of_not_ge fun hv => h (cut_zero (zero_lt_one.trans_le hL) hv)
  linarith only [hi,Phase.index_near F c,norm_le_norm_add_norm_sub' c (F.position (Phase.index F c)),
    exp_le_one_iff.mpr (neg_nonpos.mpr hF),hL]

theorem open_test (hF : 0 ≤ F.t) (hL : E+1 ≤ w.L) (he : 0 ≤ E)
    (hc : ‖c‖ ≤ E) : Phase.test F w.L c = 1 := by
  refine cut_one (by linarith only [hL,he] : 0 < w.L) ?_
  linarith only [hc,Phase.index_near F c,norm_le_norm_add_norm_sub c (F.position (Phase.index F c)),
    exp_le_one_iff.mpr (neg_nonpos.mpr hF),hL]

def Remote (F : Frame) (w : Window) (t s R H ε : ℝ) :=
  ∀ c : Point 2, R ≤ ‖c‖ → ‖c‖ ≤ 16*w.L → ∀ y : Point 2, ‖y+c‖ ≤ 1 →
    let f := Single.field F w t s c
    |cov F f (F.insert w.u 0 f (Single.length t s c)) (F.point y)| ≤
      H*(1+‖c‖)^(-3-ε)

theorem remote (hb : Optics.Constants F.ν B) (ht : 0 ≤ t) (hs : 0 < s)
    (hF : 0 ≤ F.t) (hL : 1 ≤ w.L) (hu : w.u ∈ Ioc (0:ℝ) 1)
    (hr : Remote F w t s r H ε) (hh : 0 ≤ H)
    (h₁ : 4 ≤ ‖y‖) (h₂ : ‖y+c‖ ≤ 1) (h₃ : r ≤ ‖c‖) :
    |Phase.test F w.L c * leg F w t s c y| ≤ B^3*(H*(1+‖c‖)^(-3-ε)) := by
  have hp := zero_lt_one.trans_le hb.price.1
  by_cases he : Phase.test F w.L c = 0
  · rw [he,zero_mul,abs_zero]; positivity
  have hm := hr c h₃ (visible hF hL he) y h₂
  have hi : |Single.point F w t s c y| ≤ H*(1+‖c‖)^(-3-ε) := by
    rw [Single.point,Single.legMean,cut_zero hu.1 (by linarith only [hu.2,h₁]),zero_mul,sub_zero]
    exact hm
  have hg : Phase.test F w.L c ∈ Icc (0:ℝ) 1 := cut_mem ..
  rw [abs_mul,abs_of_nonneg hg.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hg.2).trans ?_
  rw [factor,abs_mul]
  exact mul_le_mul (optical_bound hb ht hs w c y) hi (abs_nonneg _) (by positivity)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
