module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Limit
import Mathlib.Tactic

/-! Weighted grids give the same pressure inequality for the continuous spin measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

open Cyclic (heat point)

variable {β : ℝ} {R : ℕ+}

theorem heat_nonneg (N L : ℕ+) (β : ℝ) (k : ℕ) (hk : 0 < k) :
    0 ≤ heat N L β k := by
  let _ : NeZero (2*k) := ⟨by omega⟩
  refine ge_of_tendsto (Cyclic.heat_limit N L β k) (Eventually.of_forall fun n => ?_)
  exact ((gram (Diagonal.Q L β (point N n) (Cyclic.weight N n))).pow k).trace_nonneg

theorem heat_cube (N : ℕ+) (β : ℝ) (hk : R.val ≤ k) (hl : R.val ≤ L.val)
    (her : Even R.val) (hel : Even L.val) :
    heat N L β k ^ (R.val^3) ≤ heat N R β R.val ^ (k*L.val*L.val) := by
  have hp := R.pos.trans_le hk
  let _ : NeZero k := ⟨hp.ne'⟩
  let _ : NeZero (2*k) := ⟨by omega⟩
  refine le_of_tendsto_of_tendsto
    ((Cyclic.heat_limit N L β k).pow (R.val^3))
    ((Cyclic.heat_limit N R β R.val).pow (k*L.val*L.val))
    (Eventually.of_forall fun n => ?_)
  exact trace_cube β (point N n) (Cyclic.weight N n) hk hl her hel

theorem heat_power (hk : R.val ≤ k) (hl : R.val ≤ L.val) (her : Even R.val) (hel : Even L.val)
    (hd : heat N R β R.val ≤ Spectral.partition N R β R.val ^ 2) :
    heat N L β k ^ (R.val^3) ≤ Spectral.partition N R β R.val ^ (2*(k*L.val*L.val)) := by
  rw [pow_mul]
  exact (heat_cube N β hk hl her hel).trans
    (pow_le_pow_left₀ (heat_nonneg N R β R.val R.pos) hd _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
