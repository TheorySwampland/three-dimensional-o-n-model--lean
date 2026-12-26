module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Long
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Normalization

/-! The tangent bound for the Gaussian normalizer supplies exactly the
constant term needed to absorb the leading short-time displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

def bonus (N : ℕ+) := (2:ℝ)^(-d N) * (1 + d N/2)

theorem bonus_pos (N : ℕ+) : 0 < bonus N := by
  have := Shape.d_nonneg N
  unfold bonus
  positivity

theorem tangent_bound (N : ℕ+) {q : ℝ} (hq : 0 < q) :
    (2:ℝ)^(-d N) * (1 + d N*(1-q/2)) ≤ q^(-d N) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq two_pos)
  rw [Real.log_div hq.ne' two_pos.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h (Shape.d_nonneg N)
  have h₂ := Real.add_one_le_exp ((Real.log q * -d N) - (Real.log 2 * -d N))
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hq, mul_comm, ← le_div_iff₀
    (Real.exp_pos _), ← Real.exp_sub]
  linarith only [h₁,h₂]

theorem shift_bound (N : ℕ+) (hj : 0 < j) (hjm : j ≤ m) :
    bonus N ≤ (m:ℝ)/j * shift m j ^ (-d N) -
      ((m:ℝ)/j - 1) * (2:ℝ)^(-d N) := by
  have hm := hj.trans_le hjm
  have h := mul_le_mul_of_nonneg_left (tangent_bound N (shift_pos hjm hm))
    (by positivity : 0 ≤ (m:ℝ)/j)
  have he : (m:ℝ)/j * ((2:ℝ)^(-d N) * (1+d N*(1-shift m j/2))) =
      bonus N + ((m:ℝ)/j - 1) * (2:ℝ)^(-d N) := by
    unfold bonus shift
    field_simp
    ring
  rw [he] at h
  exact le_sub_iff_add_le.mpr h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
