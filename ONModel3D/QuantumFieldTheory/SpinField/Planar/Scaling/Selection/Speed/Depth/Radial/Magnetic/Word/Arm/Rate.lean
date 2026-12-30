module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Recover one scalar coefficient from a marked graph treated in the
finite radius seminorm. The endpoint price is independent of the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Filter Network Meet.Weight WordJet PowerSeries
open Finset Real

variable {κ : Type*} {F : Flow.Frame κ} {H c ε K : ℝ} {k j : ℕ}
    {t : F.Tone} {v : Direction}

/-- The two fixed decay rates and constants of all local estimates.
The first rate is used on ordinary stretches, the second on the full
perturbed diagram. -/
structure Rate where
  q : ℝ
  r : ℝ
  T : ℝ
  C : ℝ
  D : ℝ
  positive : 0 < q
  gap : q < r
  small : r ≤ 1
  merge : 1 ≤ T
  edge : 1 ≤ C
  uniform : 1 ≤ D

def test (ε : ℝ) (k j : ℕ) := exp (-(ε/(k+1:ℝ)) * j)

theorem extract (v : Direction) (hε : 0 < ε) (k j : ℕ) :
    |coeff k v| ≤ exp (ε*j) * testNorm k (test ε k j) v := by
  have hb := observe_bound k (test ε k j) v
  change |test ε k j ^ k * coeff k v| ≤ _ at hb
  rw [abs_mul,abs_of_pos (pow_pos (show 0 < test ε k j from exp_pos _) k)] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  rw [← mul_assoc,test,← exp_natCast_mul,← exp_add]
  refine le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ?_)
  have he : (k:ℝ) * (ε/(k+1:ℝ)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hε]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j)]

namespace Rate

variable (a : Rate)

def θ := a.r / (3*a.D)

def price (F : Flow.Frame κ) := Layer.price F (a.C * (a.T+a.T)) a.r

theorem pos : 0 < a.r := a.positive.trans a.gap

theorem factor : 1 ≤ a.C * (a.T+a.T) := one_le_mul_of_one_le_of_one_le a.edge
  (a.merge.trans (le_add_of_nonneg_right (zero_le_one.trans a.merge)))

theorem θ_pos : 0 < a.θ := div_pos a.pos (mul_pos (by norm_num) (zero_lt_one.trans_le a.uniform))

theorem θ_le : a.θ ≤ 1 :=
  (div_le_one (by linarith only [a.uniform] : 0 < 3*a.D)).mpr
    (a.small.trans (by linarith only [a.uniform]))

theorem estimate (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    {η z : ℝ} (hη : 0 ≤ η) (hη' : η ≤ a.θ ^ Flow.count t.val.val.2)
    (h : Split F.protect F.ratio.val (Flow.draw (Flow.kinds t.val.val) t.val.val.2)
      a.q a.r a.T a.C a.D η z) :
    z ≤ (a.T+a.T) * a.price F t := by
  have hv := Flow.valid_draw hA.le (show 1 ≤ F.ratio.val from one_le_pow₀ F.period_gt.le)
    hB (fun _ => rfl) t.val.property.1
  have hpay : a.θ * (3*a.D) ≤ a.r := by
    rw [θ,div_mul_cancel₀ _ (by linarith only [a.uniform] : 3*a.D ≠ 0)]
  have hb := h.estimate hv hA hB a.merge a.edge a.uniform a.positive.le a.gap.le a.small
    a.θ_pos.le a.θ_le hpay hη (by rw [Flow.marks_form]; exact hη')
  rw [Flow.endpoints_form,Flow.marks_form] at hb
  exact hb

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
