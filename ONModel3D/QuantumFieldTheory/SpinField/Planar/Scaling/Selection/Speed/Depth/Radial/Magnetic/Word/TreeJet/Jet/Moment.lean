module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Rate

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite sum of high moments supplies any prescribed exponential accuracy at the fixed test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable {O I J Y : Type} [Fintype O] [Fintype I] [Fintype J] [Fintype Y]
    {a b : O → ℝ} {f g u d : O → Direction}

def moment (k p : ℕ) (a : O → ℝ) (f : O → Direction) :=
  ∑ o, a o * (1+testNorm k 1 (f o))^p

theorem second (ha : ∀ o, 0 ≤ a o) (hr : 0 ≤ r) (hu : r ≤ 1) :
    square k r a f ≤ moment k 2 a f := by
  exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg ..)
      ((norm_scale hr hu k (f o)).trans (le_add_of_nonneg_left zero_le_one)) 2) (ha o)

theorem clipped (ha : ∀ o, 0 ≤ a o) (hf : ∀ o, coeff 0 (f o) = 1)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ) (p : ℕ) :
    square k r a (cut k r δ f) ≤ (r/δ)^p * moment k (p+2) a f := by
  rw [moment,mul_sum]
  exact sum_le_sum fun o _ =>
    (mul_le_mul_of_nonneg_left (clip_loss (k := k) hr hu hd (hf o) p) (ha o)).trans_eq
      (mul_left_comm ..)

theorem exponent (k : ℕ) (hα : 0 < α) (hd : 0 < δ) (M : ℝ) :
    ∃ p : ℕ, ∀ᶠ j : ℕ in atTop,
      (Arm.test α k j / δ)^p * exp j ≤ (exp (M*j)^8)⁻¹ := by
  let b := α/(k+1:ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p,hp⟩ := exists_nat_gt ((8*M+2)/b)
  have hp' := (div_lt_iff₀ hb).mp hp
  refine ⟨p,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (-(p:ℝ)*log δ)] with j hj
  rw [Arm.test,← exp_log hd,← exp_sub,← exp_natCast_mul,← exp_add,← exp_natCast_mul,
    ← exp_neg,exp_le_exp]
  push_cast
  change (p:ℝ)*(-b*j-log δ)+j ≤ _
  linarith only [hj,mul_le_mul_of_nonneg_right hp'.le (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
