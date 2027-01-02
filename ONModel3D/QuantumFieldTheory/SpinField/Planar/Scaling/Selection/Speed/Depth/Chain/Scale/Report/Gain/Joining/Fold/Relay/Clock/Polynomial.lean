module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Absorb the polynomial starting radius and fixed spectral costs at an arbitrarily small exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Filter Finset Critical TreeJet Real
open Compare (charge realCost)
open scoped Topology

variable {κ : Type} [Fintype κ] {d : Fee κ}
    {Z G L c σ β : ℝ} {r : Spacing} {j k : ℕ}

set_option maxHeartbeats 1200000

theorem polynomial (hσ : 0 < σ) (L : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, L*(j:ℝ)^k ≤ exp (σ*j) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (Real.one_lt_exp_iff.mpr hσ)
  filter_upwards [(ht.const_mul L).eventually_lt_const (by simp : L*0 < 1)] with j hj
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < exp σ^j),one_mul] at hj
  rw [mul_comm σ,Real.exp_natCast_mul]
  exact hj.le

theorem first_bound (hσ : 0 < σ) (d : Fee κ) (L : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, r.val ≤ L*(j:ℝ)^k →
      start d σ j r ≤ exp (4*σ*j) := by
  let A := charge d*d.a.T*6
  filter_upwards [polynomial hσ (L^3) (k*3),large hσ (A+1)]
    with j hv ht r hr
  have hh : r.val^3 ≤ exp (σ*j) := by
    rw [pow_mul,← mul_pow] at hv
    exact (pow_le_pow_left₀ r.property.le hr _).trans hv
  have hu : d.top (charge d) (6*exp (σ*j)) (exp (-σ*j)) ≤ exp (σ*j)*exp (σ*j) := by
    have he : exp (-σ*j) ≤ exp (σ*j) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_self hσ.le) (Nat.cast_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_right ht (Real.exp_pos (σ*j)).le
    unfold A at h₁
    unfold Fee.top
    linarith only [h₁,he]
  rw [start]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hu (pow_nonneg r.property.le 3)).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
