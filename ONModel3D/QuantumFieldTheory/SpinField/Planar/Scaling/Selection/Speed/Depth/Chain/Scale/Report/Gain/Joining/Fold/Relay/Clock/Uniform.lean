module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Relax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the starting radius for the real error and one exponential allowance for every positive coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Filter Finset Critical TreeJet Real
open WordJet (Direction)
open Compare (charge realCost)
open scoped Topology

variable {κ : Type} [Fintype κ] {d : Fee κ}
    {Z G L c σ β : ℝ} {r : Spacing} {j k : ℕ}

set_option maxHeartbeats 1200000

def price (d : Fee κ) (c G Z σ β : ℝ) (k j : ℕ) :=
  factor d c G Z * (((j:ℝ)^k)^(-β)+exp (-σ*j))

theorem price_nonneg (d : Fee κ) (c G Z σ β : ℝ) (k j : ℕ) :
    0 ≤ price d c G Z σ β k j :=
  mul_nonneg (factor_nonneg ..) (add_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_pos _).le)

variable {Ω : Type} [Fintype Ω] {S : System Ω κ}
    {O X : Ω → Direction} {n i : ℕ} {B v : ℝ}

theorem uniform (hj : 1 ≤ j) (hβ : 0 < β) (hb : 0 < B) (hr : d.rate B ≤ 1)
    (hv : (j:ℝ)^k ≤ v) (hs : start d σ j r ≤ exp (4*σ*j))
    (hp : positive d σ j ≤ exp (4*σ*j))
    (h : Lag.Terminal S B r.val O X i n (d.rate B)
      (start d σ j r*d.rate B^i) (positive d σ j)
      (scalar d σ j c G Z (G*v^(-β))) 0) :
    Lag.Terminal S B r.val O X i n (d.rate B)
      (exp (4*σ*j)) (exp (4*σ*j)) (price d c G Z σ β k j) 0 := by
  have hρ : 0 ≤ d.rate B := mul_nonneg (pow_nonneg hb.le _) d.a.pos.le
  have hj' := zero_lt_one.trans_le (Nat.one_le_cast.mpr hj : 1 ≤ (j:ℝ))
  have hv' := pow_pos hj' k
  refine relax h hρ ?_ hp ?_
  · exact (mul_le_mul_of_nonneg_right hs (pow_nonneg hρ _)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hρ hr))
  exact scalar_bound d c G Z σ j (Real.rpow_nonneg (hv'.le.trans hv) _)
    (Real.rpow_le_rpow_of_nonpos hv' hv (neg_nonpos.mpr hβ.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
