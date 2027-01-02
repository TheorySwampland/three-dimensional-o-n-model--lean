module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Extract the sharply decaying real coefficient while keeping all positive coefficients at one small exponential price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Filter Finset Critical TreeJet Real
open Compare (charge realCost)
open scoped Topology

variable {κ : Type} [Fintype κ] {d : Fee κ}
    {Z G L c σ β : ℝ} {r : Spacing} {j k : ℕ}

set_option maxHeartbeats 1200000

def mult (d : Fee κ) := (Fintype.card κ:ℝ)*5/d.a.r

theorem cut_eq (d : Fee κ) (K E : ℝ) :
    d.cut K E = mult d * K * d.a.T * d.u.M + mult d * E := by
  unfold mult Fee.cut Fee.top
  ring

theorem positive_bound (hσ : 0 < σ) (d : Fee κ) :
    ∀ᶠ j : ℕ in atTop, positive d σ j ≤ exp (4*σ*j) := by
  let A := mult d * charge d * d.a.T * d.u.M + |mult d|
  filter_upwards [large (show 0 < 3*σ by positivity) A] with j hj
  have he : exp (-σ*j) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (Nat.cast_nonneg _))
  have hh : d.cut (charge d) (exp (-σ*j)) ≤ A := by
    rw [cut_eq]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) he))
  refine (mul_le_mul_of_nonneg_left (hh.trans hj) (Real.exp_pos (σ*j)).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

def factor (d : Fee κ) (c G Z : ℝ) :=
  |mult d * (realCost d c G Z G*d.u.M₀) * d.a.T * d.u.M| + |mult d|

theorem factor_nonneg (d : Fee κ) (c G Z : ℝ) : 0 ≤ factor d c G Z := by
  unfold factor
  positivity

theorem scalar_bound (d : Fee κ) (c G Z σ : ℝ) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    scalar d σ j c G Z (G*a) ≤ factor d c G Z * (b+exp (-σ*j)) := by
  let H := mult d * (realCost d c G Z G*d.u.M₀) * d.a.T * d.u.M
  have he : scalar d σ j c G Z (G*a) = H*a+mult d*exp (-σ*j) := by
    rw [scalar,cut_eq]
    unfold H realCost
    ring
  rw [he,mul_add]
  apply add_le_add
  · exact mul_le_mul ((le_abs_self H).trans (le_add_of_nonneg_right (abs_nonneg _)))
      hb ha (factor_nonneg ..)
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_left (abs_nonneg H))) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
