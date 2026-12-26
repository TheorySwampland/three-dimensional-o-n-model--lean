module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Energy
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Norm
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Trace
import Mathlib.Tactic

/-! The ordinary cube has a closing permutation in diagonal coordinates. Removing it
reduces comparisons of all sufficiently separated widths to the face-diagonal bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

open scoped Matrix.Norms.L2Operator

theorem even_two (hL : Even L.val) : 2 ≤ L.val := by
  obtain ⟨j,hj⟩ := hL
  have := L.pos
  omega

theorem grid_cube {P : Type} [DecidableEq P] [Fintype P] (L : ℕ+) (β : ℝ)
    (x : P → Spin N) (w : P → ℝ) :
    Diagonal.total (L := L) β x w (fun _ => 1) = (Diagonal.Q L β x w ^ L.val).trace := by
  rw [Diagonal.total_rows false 0 β x w _ (fun _ => 1) (fun _ => rfl), Diagonal.trace_power]
  simp only [mul_one]

theorem grid_le {P : Type} [DecidableEq P] [Fintype P] (β : ℝ) (x : P → Spin N)
    (w : P → ℝ) {p : ℕ} (hp : L.val = 2*p) :
    Diagonal.total (L := L) β x w (fun _ => 1) ≤ (Diagonal.D L β x w ^ p).trace := by
  have hd := (Diagonal.D_psd L β x w).pow p
  have hq := congrArg (fun n : ℕ => Diagonal.Q L β x w ^ n) hp
  rw [grid_cube, hq, Diagonal.Q_even, Diagonal.shift_pow, Matrix.trace_mul_comm]
  exact (le_abs_self _).trans ((Cyclic.abs_trace_one hd _).trans
    (mul_le_of_le_one_right hd.trace_nonneg (Diagonal.norm_shift_le P _)))

theorem cube_le (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) {p : ℕ} (hp : L.val = 2*p) :
    Spectral.partition N L β L.val ≤ Cyclic.heat N L β p := by
  have hn := even_two hL
  let _ : NeZero (2*p) := ⟨by omega⟩
  refine le_of_tendsto_of_tendsto (Cyclic.total_limit N L hβ hn) (Cyclic.heat_limit N L β p)
    (Eventually.of_forall fun n => ?_)
  exact grid_le β (Cyclic.point N n) (Cyclic.weight N n) hp

theorem pressure_le (N : ℕ+) (hβ : 0 ≤ β) (hR : Even R.val) (hL : Even L.val)
    (hl : 2 * R.val ≤ L.val) :
    pressure N L β ≤ pressure N R β := by
  have hz := Periodic.partition_pos N L hβ (even_two hL)
  have hp : L.val = 2 * (L.val/2) := (Nat.mul_div_cancel' hL.two_dvd).symm
  have hx := Skew.heat_power (by omega : R.val ≤ L.val/2) (by omega : R.val ≤ L.val) hR hL
    (Skew.double_cover N R hβ hR)
  rw [show 2 * (L.val / 2 * L.val * L.val) = L.val^3 by
    rw [← mul_assoc, ← mul_assoc, ← hp]; ring] at hx
  have hy := Real.log_le_log (pow_pos hz (R.val^3))
    ((pow_le_pow_left₀ hz.le (cube_le N hβ hL hp) _).trans hx)
  rw [Real.log_pow, Real.log_pow] at hy
  push_cast at hy
  rw [pressure, pressure, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_comm] using hy

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
