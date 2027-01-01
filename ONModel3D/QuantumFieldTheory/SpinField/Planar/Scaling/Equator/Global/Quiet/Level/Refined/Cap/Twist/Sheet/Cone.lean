module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Boost each entire enlarged sector into a single horizontal
double cone. The radius does not depend on the height or level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

/-- A point of the enlarged angular window. -/
structure Band (u w L : ℝ) (e z : ℂ) : Prop where
  height : 0 < u
  width : 0 < w
  unit : ‖e‖ = 1
  inside : ‖z‖ ≤ 1-u/8
  close : dist z e ≤ L*w

def size (L : ℝ) := 40+10*L^2+16*L

def cone (r : ℝ) : Set (ℝ × ℂ) := {p | |p.1|+‖p.2‖ < r}

theorem boost_bound (hs : |σ| = 1) (hp : 0 ≤ w * plus σ e p) (hm : 0 ≤ minus σ e p / w) :
    |(boost σ w e p).1| + ‖(boost σ w e p).2‖ ≤
      w * plus σ e p + minus σ e p / w + |cross e p| := by
  refine (add_le_add le_rfl (Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  rw [boost_time,abs_mul,hs,one_mul,abs_of_nonneg (by positivity : 0 ≤
    (w*plus σ e p + minus σ e p/w)/2),boost_real,boost_imag]
  have ht : |(w*plus σ e p - minus σ e p/w)/2| ≤ (w*plus σ e p + minus σ e p/w)/2 :=
    abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩
  linarith only [ht]

namespace Band

variable (h : Band u w L e z)

include h

theorem margin : u/8 ≤ 1-‖z‖^2 := by
  have hz : ‖z‖ ≤ 1 := by linarith only [h.inside,h.height]
  linarith only [h.inside,mul_le_mul_of_nonneg_left hz (norm_nonneg z)]

theorem factor : u/(1-‖z‖^2) ∈ Ioc (0:ℝ) 8 := by
  have hu := h.height
  have hd : 0 < 1-‖z‖^2 := by linarith only [h.margin,hu]
  exact ⟨div_pos hu hd,(div_le_iff₀ hd).mpr (by linarith only [h.margin])⟩

theorem first (hs : |σ| = 1) :
    w*plus σ e (inverse σ u z) ∈ Icc (0:ℝ) (32*w) := by
  rw [plus_eq hs h.unit,← div_mul_eq_mul_div]
  have hw := h.width
  have hp := h.factor
  refine ⟨mul_nonneg hw.le (mul_nonneg hp.1.le (sq_nonneg _)),?_⟩
  have hn : ‖z+e‖ ≤ 2 := (norm_add_le z e).trans
    (by linarith only [h.unit,h.inside,h.height])
  have he := mul_le_mul hp.2 (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left he hw.le]

theorem second (hs : |σ| = 1) :
    minus σ e (inverse σ u z)/w ∈ Icc (0:ℝ) (8*L^2*w) := by
  rw [minus_eq hs h.unit,← div_mul_eq_mul_div]
  have hw := h.width
  have hp := h.factor
  refine ⟨div_nonneg (mul_nonneg hp.1.le (sq_nonneg _)) hw.le,(div_le_iff₀ hw).mpr ?_⟩
  exact (mul_le_mul hp.2 (pow_le_pow_left₀ dist_nonneg h.close 2)
    (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem third (σ : ℝ) : |cross e (inverse σ u z)| ≤ 16*L*w := by
  rw [cross,inverse,mul_smul_comm,Complex.smul_im,smul_eq_mul,abs_mul,
    mul_div_assoc,abs_of_pos (mul_pos two_pos h.factor.1)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.factor.2 zero_le_two)
    ((cross_le h.unit z).trans h.close) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem contains (hs : |σ| = 1) : boost σ w e (inverse σ u z) ∈ cone (size L*w) := by
  have hf := h.first hs
  have hm := h.second hs
  refine (boost_bound hs hf.1 hm.1).trans_lt ?_
  unfold size
  linarith only [hf.2,hm.2,h.third σ,h.width,mul_nonneg (sq_nonneg L) h.width.le]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
