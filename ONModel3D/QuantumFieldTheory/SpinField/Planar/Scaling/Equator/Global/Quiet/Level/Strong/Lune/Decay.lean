module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For b = m^(-99/100), the separation error is m^(-1/100)
and the integrated arc cost has the factor m^(-63/100). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Filter Real Set
open scoped Topology

def exponent : ℝ := 99/100

theorem exponent_mem : exponent ∈ Ioo (0:ℝ) 1 := by
  constructor <;> norm_num [exponent]

def gap (m : ℝ) := m^(-exponent)

def payment (C l m : ℝ) :=
  C*(m*gap m)^36*(3000*gap m/l^2*log (l/(3000*gap m)))

variable {l m : ℝ}

theorem gap_mul (hm : 0 < m) : m * gap m = m^((1:ℝ)/100) := by
  rw [show (1:ℝ)/100 = 1 + (-exponent) by norm_num [exponent],rpow_add hm,rpow_one,gap]

theorem gap_pow (hm : 0 < m) :
    (m*gap m)^36 * gap m = m^(-((63:ℝ)/100)) := by
  rw [gap_mul hm,← rpow_mul_natCast hm.le,gap,← rpow_add hm]
  norm_num [exponent]

theorem cost_eq (C : ℝ) (hl : 0 < l) (hm : 0 < m) :
    payment C l m = (C*3000/l^2) *
      (log (l/3000) * m^(-((63:ℝ)/100)) + exponent * (log m/m^((63:ℝ)/100))) := by
  have hb : 0 < gap m := rpow_pos_of_pos hm _
  have he : log (l/(3000*gap m)) = log (l/3000) + exponent * log m := by
    rw [log_div hl.ne' (mul_pos (by norm_num) hb).ne',log_mul (by norm_num) hb.ne',
      log_div hl.ne' (by norm_num),gap,log_rpow hm]
    ring
  calc
    payment C l m = C*3000/l^2 * ((m*gap m)^36 * gap m) * log (l/(3000*gap m)) := by
      unfold payment
      ring
    _ = _ := by rw [he,gap_pow hm,rpow_neg hm.le]; ring

theorem payment_zero (C : ℝ) (hl : 0 < l) : Tendsto (payment C l) atTop (𝓝 0) := by
  have hh : (0:ℝ) < 63/100 := by norm_num
  have ht := (((tendsto_rpow_neg_atTop hh).const_mul (log (l/3000))).add
    ((isLittleO_log_rpow_atTop hh).tendsto_div_nhds_zero.const_mul exponent)).const_mul (C*3000/l^2)
  simp only [mul_zero,add_zero] at ht
  exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hm => (cost_eq C hl hm).symm)

theorem price_zero (C K : ℝ) (hl : 0 < l) :
    Tendsto (fun m : ℝ => 3*(1/(m*gap m)^1) + 4*K*payment C l m) atTop (𝓝 0) := by
  have he : Tendsto (fun m : ℝ => 1/(m*gap m)^1) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/100 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
    rw [pow_one,gap_mul hm,one_div (m^((1:ℝ)/100)),rpow_neg hm.le]
  simpa only [mul_zero,add_zero] using
    (he.const_mul 3).add ((payment_zero C hl).const_mul (4*K))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
