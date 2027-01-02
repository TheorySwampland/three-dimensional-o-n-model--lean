module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Evaluate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the prices of the raw normalized letter and its clipped prediction. The growing price is charged only against the high-precision sparse tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

structure Budget (k : ℕ) where
  R : ℝ
  t : ℝ
  E : ℝ
  η : ℝ
  M : ℝ
  Z : ℝ
  H : ℝ
  large : 2 ≤ R
  positive : 0 < t
  mark : 1 ≤ Z
  clip : 1 ≤ H
  paid : H ≤ M
  price : 3*Z^2 ≤ M
  trunc : (R⁻¹)^(k+1) ≤ η
  small : 3*((k:ℝ)+1)*η*M^2 ≤ E
  root : 5*η*M^5 ≤ (E/M)^2
  cheap : η ≤ 1

namespace Budget
variable (p : Budget k)

def radius := p.t*p.R

theorem wide : 1 ≤ p.R := le_trans (by norm_num) p.large
theorem base : 1 ≤ p.M := p.clip.trans p.paid
theorem bound : 0 < p.M := zero_lt_one.trans_le p.base
theorem lower : 0 < p.Z := zero_lt_one.trans_le p.mark
theorem sup : 0 < p.H := zero_lt_one.trans_le p.clip

theorem error : 0 ≤ p.η :=
  (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans p.wide)) _).trans p.trunc

theorem scale : 3*p.Z ≤ p.M :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ p.mark two_ne_zero) (by norm_num)).trans p.price

theorem input : p.Z ≤ p.M :=
  (le_mul_of_one_le_left p.lower.le (by norm_num : (1:ℝ) ≤ 3)).trans p.scale

theorem small_pair : p.η*(p.M*p.M) ≤ p.E := by
  have hh := p.error
  have hm := p.bound
  exact (le_mul_of_one_le_left (show 0 ≤ p.η*(p.M*p.M) by positivity)
    (show 1 ≤ 3*((k:ℝ)+1) by linarith only [Nat.cast_nonneg (α := ℝ) k])).trans
      ((show 3*((k:ℝ)+1)*(p.η*(p.M*p.M)) = 3*((k:ℝ)+1)*p.η*p.M^2 by ring).trans_le p.small)

theorem small_mark : p.η*p.Z*p.M ≤ p.E := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.input p.bound.le)
    p.error).trans p.small_pair

theorem small_raw : p.η*p.M ≤ p.E :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right p.bound.le p.base) p.error).trans p.small_pair

theorem small_clip : p.η*p.H ≤ p.E :=
  (mul_le_mul_of_nonneg_left p.paid p.error).trans p.small_raw

theorem nonneg : 0 ≤ p.E := (mul_nonneg p.error p.bound.le).trans p.small_raw

theorem relative : p.η ≤ p.E :=
  (le_mul_of_one_le_right p.error p.base).trans p.small_raw

theorem loss_le : loss k p.R*p.H ≤ p.E := by
  have hx := p.error
  have hy := p.sup
  have hh : p.H ≤ p.M^2 := p.paid.trans (le_self_pow₀ p.base two_ne_zero)
  rw [loss,mul_comm ((k:ℝ)+1)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left p.trunc (by positivity)) hh hy.le
    (by positivity)).trans p.small

theorem unit : loss k p.R ≤ p.E := by
  have := p.wide
  exact (le_mul_of_one_le_right (by unfold loss; positivity) p.clip).trans p.loss_le

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
