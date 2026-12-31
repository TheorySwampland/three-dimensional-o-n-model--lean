module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving the midpoint of the experiment to the real point two.
The projected interval is defined by both real endpoints, so the
gap estimate is independent of the ratio of length and separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Refined.Latitude (center)

def turn (z : ℂ) := center 1 z
def axis (x : ℝ) := 2*(x+2)/(2-x)
def region := Icc (-(1/8):ℝ) (1/8)

theorem turn_eq (z : ℂ) : turn z = 2*(z+2)/(2-z) := by simp [turn,Refined.Latitude.center]

theorem axis_bound {x : ℝ} (hx : x ∈ region) : axis x ∈ Icc (3/2:ℝ) (5/2) := by
  have hp : 0 < 2-x := by linarith only [hx.2]
  rw [axis,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hx.1,hx.2]

theorem slope {x y : ℝ} (hx : x ∈ region) (hy : y ∈ region) (h : x ≤ y) :
    y-x ≤ axis y-axis x ∧ axis y-axis x ≤ 4*(y-x) := by
  have hp : 0 < 2-x := by linarith only [hx.2]
  have hq : 0 < 2-y := by linarith only [hy.2]
  have hl : 2 ≤ (2-x)*(2-y) := by
    apply le_trans _ (mul_le_mul (show 3/2 ≤ 2-x by linarith only [hx.2])
      (show 3/2 ≤ 2-y by linarith only [hy.2]) (by norm_num) hp.le)
    norm_num
  have hu : (2-x)*(2-y) ≤ 8 := by
    exact (mul_le_mul (show 2-x ≤ 5/2 by linarith only [hx.1])
      (show 2-y ≤ 5/2 by linarith only [hy.1]) hq.le (by norm_num)).trans (by norm_num)
  have he : axis y-axis x = 8*(y-x)/((2-x)*(2-y)) := by
    rw [axis,axis]
    field_simp
    ring
  rw [he,le_div_iff₀ (mul_pos hp hq),div_le_iff₀ (mul_pos hp hq)]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)],
    by linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]⟩

theorem normal_eq (z : ℂ) :
    (turn z).im = 8*z.im / ‖2-z‖^2 := by
  rw [turn_eq,Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem turn_pos (hz : 0 < z.im) : 0 < (turn z).im := by
  have he : (2:ℂ) ≠ z := fun h => by rw [← h] at hz; norm_num at hz
  rw [normal_eq]
  exact div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)))

theorem turn_neg (hz : z.im < 0) : (turn z).im < 0 := by
  have he : (2:ℂ) ≠ z := fun h => by rw [← h] at hz; norm_num at hz
  rw [normal_eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hz)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)))

theorem across (hz : z.re ∈ region) (h : |z.im| < r) :
    |(turn z).re-axis z.re| < 8*r ∧ |(turn z).im| < 8*r := by
  have hh : 1 ≤ ‖2-z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,Complex.re_ofNat]
    exact le_trans (by linarith only [hz.2] : 1 ≤ 2-z.re) (le_abs_self _)
  have hp : 1 ≤ 2-z.re := by linarith only [hz.2]
  have hn := norm_pos_iff.mp (one_pos.trans_le hh)
  have hq : (2:ℂ) - z.re ≠ 0 := by exact_mod_cast (one_pos.trans_le hp).ne'
  have he : turn z-(axis z.re:ℂ) = 8*(z-(z.re:ℂ))/((2-z)*(2-(z.re:ℂ))) := by
    rw [turn_eq,axis]
    push_cast
    field_simp
    ring
  have hu : ‖turn z-(axis z.re:ℂ)‖ < 8*r := by
    rw [he,norm_div,norm_mul,norm_mul,show ‖(8:ℂ)‖ = 8 by norm_num,
      show z-(z.re:ℂ) = z.im*Complex.I by rw [sub_eq_iff_eq_add',Complex.re_add_im],
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have ht : 1 ≤ ‖(2:ℂ)-(z.re:ℂ)‖ := by
      rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hp)]
      exact hp
    exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hh ht)).trans_lt
      (mul_lt_mul_of_pos_left h (by norm_num))
  exact ⟨by simpa using (Complex.abs_re_le_norm _).trans_lt hu,
    by simpa using (Complex.abs_im_le_norm _).trans_lt hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
