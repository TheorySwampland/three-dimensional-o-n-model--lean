module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Divide a fixed width reserve equally between all possible insertions at the requested degree. Each linear volume or diagram factor then costs a single power of the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


variable {B d : ℝ}

def factor (B d : ℝ) := (1+d⁻¹)*B

theorem factor_one (hB : 1 ≤ B) (hd : 0 < d) : 1 ≤ factor B d :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hB

private theorem damp_size (hd : 0 < d) (hn : 0 < n) (x : ℝ) :
    Real.exp (-(d/n)*x) * x ≤ n * d⁻¹ := by
  have hp := div_pos hd (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  apply le_of_mul_le_mul_left _ hp
  rw [neg_mul,Real.exp_neg]
  calc
    _ = ((d/n)*x) / Real.exp (d/n*x) := by ring
    _ ≤ 1 := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      rw [one_mul]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = _ := by field_simp

theorem damp_loss (hB : 1 ≤ B) (hd : 0 < d) (hn : 0 < n) (hx : X.card ≤ n)
    (F : Frame κ) (w : Flow.Family) (i : ℕ) :
    damp F (d/n) w * ((X.card+Slot.size F w) * B^(i+1)) ≤ n * factor B d ^ (i+1) := by
  have hp : 0 < B := one_pos.trans_le hB
  have he : damp F (d/n) w * (X.card+Slot.size F w) ≤ n * (1+d⁻¹) := by
    rw [mul_add,mul_add,mul_one]
    exact add_le_add ((mul_le_of_le_one_left (Nat.cast_nonneg X.card)
      ((le_abs_self _).trans (damp_bound F (by positivity) w))).trans (Nat.cast_le.mpr hx))
      (damp_size hd hn _)
  rw [← mul_assoc,factor,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
