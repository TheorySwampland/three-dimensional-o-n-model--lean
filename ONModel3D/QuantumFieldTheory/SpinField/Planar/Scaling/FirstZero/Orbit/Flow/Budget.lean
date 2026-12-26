module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Capacity

/-! Fix a common shell comparison along the inward return. The
capacity is chosen before the transfer time and remains valid for
all sufficiently late radii of that return. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow

open Collision Filter

variable {ν : State} {X : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Γ : Ring.Gauge} {q : Cycle}

theorem capacity_at (h : SelectedAt ν X z μ Γ q) :
    ∃ C M : ℝ, 256 ≤ C ∧ Ring.CapacityAt ν z Γ C M ∧
      ∀ᶠ r in (q.radial : Filter ℝ), Γ.Comparable r C := by
  obtain ⟨C,hC,hr⟩ := h.inward 4 (by norm_num)
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨M,hM⟩ := Ring.exists_capacity_at h.control C hc
  refine ⟨C,M,hC,hM,?_⟩
  filter_upwards [hr] with r hp s hs hsr
  exact hp.trans (mul_le_mul_of_nonneg_left (h.control.decrease hs hsr) hc.le)

theorem budget_for_at (h : SelectedAt ν X z μ Γ q) (T : ℝ) :
    ∃ Q : Evolution.BudgetAt ν z Γ, Ready q Q ∧ Q.M * |T| ≤ Q.T := by
  obtain ⟨C,M,hC,hc,hr⟩ := capacity_at h
  obtain ⟨Q,hQ,hm,ht⟩ := Evolution.budget_at h.control hC hc (mul_nonneg hc.1.le (abs_nonneg T))
  refine ⟨Q,?_,by rw [hm,ht]⟩
  rwa [Ready,hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow
