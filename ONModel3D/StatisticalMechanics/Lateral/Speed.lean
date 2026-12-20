module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Bound
public import ONModel3D.StatisticalMechanics.Prism.Convex
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Growth of the free partition sequence at a fixed cross section,
ising-ii/center.md, lines 3–7 and 20–27, and lateral.md, lines 18–24.
The exponential bound on the transfer controls every discrete slope
by convexity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter Prism
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

def speed : ℝ := ⨆ n, slope A.pressure n

theorem slope_le_log_scale (n : ℕ) : slope A.pressure n ≤ Real.log A.scale := by
  have hb : 0 < ‖A.b‖^2 := by
    simpa only [pow_zero, mul_one] using (A.partition_pos 0).trans_le (A.partition_le_scale 0)
  by_contra! ht
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((Real.log (‖A.b‖^2) + n * Real.log A.scale - A.pressure n) /
      (slope A.pressure n - Real.log A.scale))
  rw [div_lt_iff₀ (sub_pos.mpr ht)] at hm
  have hu := Real.log_le_log (A.partition_pos (n+m)) (A.partition_le_scale (n+m))
  rw [Real.log_mul hb.ne' (pow_pos A.scale_pos _).ne', Real.log_pow A.scale, Nat.cast_add] at hu
  change A.pressure (n+m) ≤ _ at hu
  linarith only [hm, hu, (secant_bounds A.monotone_slope n m).1]

theorem speed_le_log_scale : speed A ≤ Real.log A.scale :=
  ciSup_le (slope_le_log_scale A)

theorem slope_bddAbove : BddAbove (Set.range (slope A.pressure)) :=
  ⟨_, Set.forall_mem_range.mpr (slope_le_log_scale A)⟩

theorem slope_le_speed (n : ℕ) : slope A.pressure n ≤ speed A :=
  le_ciSup (slope_bddAbove A) n

theorem tendsto_slope : Tendsto (slope A.pressure) atTop (𝓝 (speed A)) :=
  tendsto_atTop_ciSup A.monotone_slope (slope_bddAbove A)

theorem pressure_gap_le (m n : ℕ) :
    A.pressure (m+n) - A.pressure m ≤ n * speed A :=
  (secant_bounds A.monotone_slope m n).2.trans
    (mul_le_mul_of_nonneg_left (slope_le_speed A _) (Nat.cast_nonneg _))

theorem pressure_le_speed (n : ℕ) :
    A.pressure n ≤ A.pressure 0 + n * speed A := by
  rw [add_comm, ← sub_le_iff_le_add]
  simpa only [zero_add] using pressure_gap_le A 0 n

theorem partition_le_speed (n : ℕ) :
    A.partition n ≤ A.partition 0 * Real.exp (speed A)^n := by
  have h := Real.exp_le_exp.mpr (pressure_le_speed A n)
  rwa [Transfer.pressure, Transfer.pressure, Real.exp_add, Real.exp_natCast_mul,
    Real.exp_log (A.partition_pos _), Real.exp_log (A.partition_pos _)] at h

theorem tendsto_pressure_gap (n : ℕ) :
    Tendsto (fun m : ℕ => A.pressure (2*m+n) - A.pressure (2*m)) atTop
      (𝓝 ((n : ℝ) * speed A)) := by
  have hd : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2*m by omega) tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (((tendsto_slope A).comp hd).const_mul (n : ℝ)) tendsto_const_nhds
    (fun m => (secant_bounds A.monotone_slope (2*m) n).1)
    (fun m => pressure_gap_le A (2*m) n)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end
