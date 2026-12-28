module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Capacity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The fixed macroscopic window and all returning inner shells
share one capacity. The outward comparison is chosen separately
before any of the signed transfer times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open FirstZero.Orbit (Cycle)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem common (h : SelectedAt ν S z μ Γ q) (W : Peak.Windows) :
    ∃ Q : BudgetAt ν z Γ, Flow.Ready q Q ∧ Γ.rate W.r ≤ Q.C ∧ 1 ≤ Q.T := by
  obtain ⟨C,_,hC,_,hr⟩ := Flow.capacity_at h
  let A := max C (Γ.rate W.r)
  have ha : 256 ≤ A := hC.trans (le_max_left ..)
  obtain ⟨M,hM⟩ := Return.Odd.exists_capacity_at h.control A (by linarith only [ha])
  obtain ⟨Q,hQ,_,ht⟩ := Flow.budget_at h.control ha hM zero_le_one
  refine ⟨Q,?_, hQ.symm ▸ (le_max_right ..), ht.ge⟩
  filter_upwards [hr] with r hr'
  exact Ring.Gauge.Comparable.mono hr' ((le_max_left _ _).trans_eq hQ.symm)

theorem remote (h : SelectedAt ν S z μ Γ q) (k : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ R in q.far, Probe.Ratio Γ k H R := by
  obtain ⟨C,hC,hc⟩ := h.outward 1 zero_lt_one
  have hC₀ : 0 < C := by linarith only [hC]
  refine ⟨C^(2*(k+2)),by positivity,?_⟩
  filter_upwards [hc, (eventually_gt_atTop 0).filter_mono q.far_le] with R he hr
  rw [one_mul] at he
  exact (pow_le_pow_left₀ (Γ.pos hr).le he _).trans_eq (mul_pow ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
