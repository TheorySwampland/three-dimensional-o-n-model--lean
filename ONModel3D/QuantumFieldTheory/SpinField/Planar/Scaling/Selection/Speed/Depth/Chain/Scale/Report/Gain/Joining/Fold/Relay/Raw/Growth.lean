module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Absorb the raw insertion and volume factors at one exponential price per arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Filter Finset WordJet PowerSeries TreeJet
open Real (exp log)
open scoped Classical Topology

variable {Ω κ : Type} [Fintype Ω] [Fintype κ]
    {S : System Ω κ} {k i j l : ℕ}
    {F X O Y : Ω → Direction} {D E H M P ε δ Z L B R : ℝ}

theorem growth (Z H : ℝ) (l : ℕ) :
    ∀ᶠ j : ℕ in atTop, Z * exp (H*j)^l ≤ exp ((1+l*H)*j) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop Z] with j hj
  have hu := hj.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ exp (H*j)^l)).trans_eq ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  ring

theorem volume_le (hb : 0 < B) (hr : 0 < R) (hm : 0 < M) (ht : B^i*R ≤ M^j) :
    |volume B R i| ≤ exp ((3*log M)*j) := by
  have hv : exp ((3*log M)*j) = (M^j)^3 := by
    calc
      _ = exp (((3:ℕ):ℝ)*((j:ℝ)*log M)) := by congr 1; push_cast; ring
      _ = _ := by rw [Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hm]
  rw [hv,volume,abs_of_pos (by positivity),mul_comm R]
  exact pow_le_pow_left₀ (by positivity) ht _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
