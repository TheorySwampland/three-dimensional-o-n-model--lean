module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Expense
import Mathlib.Tactic

/-! Quadratic expenses used to compare the gain before and after
resampling at one mesh observation, as in centerstep/stream.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair

open MeasureTheory Finset
open Four.Stream
open Leaf (Side)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R τ a : ℝ} {t : E → ℝ}

def moment (N : ℕ+) (β : ℝ) := Old.D β + 2 * Fresh.cost N β

def constant (N : ℕ+) (β : ℝ) := moment N β + 24

theorem constant_pos (N : ℕ+) {β : ℝ} (hβ : 0 < β) : 0 < constant N β := by
  have := Old.D_pos hβ
  have := Fresh.cost_pos N hβ
  unfold constant moment
  positivity

theorem scale_nonneg (C s : ℝ) : 0 ≤ Damage.scale C s := by
  unfold Damage.scale
  positivity

variable (G) (t : E → ℝ) (Δ : ℝ) (j : Fin m)

def reading (ω : World N V E m) := G.gain t (Polar.time Δ j) (now ω (j.val+1))

def entry (i : Side E) (z : Reload.Sample N V E m) :=
  Damage.old G t i (Polar.time Δ j) (now z.1 (j.val+1)) ^ 2 +
    Real.log ‖G.A z.2.2.1.1 (Leaf.corner G.u G.v i) true‖ ^ 4 +
    Real.log ‖z.2.2.1.2 (i.1,true)‖ ^ 4

def energy (z : Reload.Sample N V E m) := ∑ i, entry G t Δ j i z

theorem entry_nonneg (i : Side E) (z : Reload.Sample N V E m) : 0 ≤ entry G t Δ j i z := by
  unfold entry
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair
end
