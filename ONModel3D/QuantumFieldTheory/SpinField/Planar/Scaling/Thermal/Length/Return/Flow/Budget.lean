module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice

/-! Choose the layer price on the inward return and allow the
absolute dose of both endpoints. The time horizon is arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow

open Collision Filter
open FirstZero.Orbit (Cycle)
open Return.Odd (CapacityAt exists_capacity_at)

variable {ν : Path} {X : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle}

theorem budget_at (h : Control ν z Γ)
    {C M : ℝ} (hC : 256 ≤ C) (hc : CapacityAt ν z Γ C M) {T : ℝ} (ht : 0 ≤ T) :
    ∃ Q : BudgetAt ν z Γ, Q.C = C ∧ Q.M = M ∧ Q.T = T := by
  obtain ⟨η,hη,h₂⟩ := Collision.Odd.leak_exists (2*T) (by positivity)
  have hT : T ≤ 2*T := by rw [two_mul]; exact le_add_of_nonneg_right ht
  have h₁ : η * T * Real.exp (8*T) ≤ 1/4 := by
    refine le_trans ?_ h₂
    gcongr
  exact ⟨⟨C,M,T,η,h,hc,hC,ht,hη,h₁,h₂⟩,rfl,rfl,rfl⟩

theorem capacity_at (h : SelectedAt ν X z μ Γ q) :
    ∃ C M : ℝ, 256 ≤ C ∧ CapacityAt ν z Γ C M ∧
      ∀ᶠ r in (q.radial : Filter ℝ), Γ.Comparable r C := by
  obtain ⟨C,hC,hr⟩ := h.inward 4 (by norm_num)
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) hC
  obtain ⟨M,hM⟩ := exists_capacity_at h.control C hc
  refine ⟨C,M,hC,hM,?_⟩
  filter_upwards [hr] with r hp s hs hsr
  exact hp.trans (mul_le_mul_of_nonneg_left (h.control.decrease hs hsr) hc.le)

theorem budget_for_at (h : SelectedAt ν X z μ Γ q) (T : ℝ) :
    ∃ Q : BudgetAt ν z Γ, Ready q Q ∧ Q.M * |T| ≤ Q.T := by
  obtain ⟨C,M,hC,hc,hr⟩ := capacity_at h
  obtain ⟨Q,hQ,hm,ht⟩ := budget_at h.control hC hc (mul_nonneg hc.1.le (abs_nonneg T))
  refine ⟨Q,?_,by rw [hm,ht]⟩
  rwa [Ready,hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow
