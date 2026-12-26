module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Capacity

/-! Choose the leakage bound for both endpoints at once using twice
the prescribed total. Subdividing a signed time preserves the total
absolute dose while making each step admissible. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem budget_at {Γ : Ring.Gauge} (h : Ring.Control ν z Γ)
    {C M : ℝ} (hC : 256 ≤ C) (hc : Ring.CapacityAt ν z Γ C M) {T : ℝ} (ht : 0 ≤ T) :
    ∃ Q : BudgetAt ν z Γ, Q.C = C ∧ Q.M = M ∧ Q.T = T := by
  obtain ⟨η,hη,h₂⟩ := Odd.leak_exists (2*T) (by positivity)
  have hT : T ≤ 2*T := by rw [two_mul]; exact le_add_of_nonneg_right ht
  have h₁ : η * T * Real.exp (8*T) ≤ 1/4 := by
    refine le_trans ?_ h₂
    gcongr
  exact ⟨⟨C,M,T,η,h,hc,hC,ht,hη,h₁,h₂⟩,rfl,rfl,rfl⟩

theorem budget (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {C M : ℝ} (hC : 256 ≤ C) (hc : Ring.Capacity ν z Δ C M) {T : ℝ} (ht : 0 ≤ T) :
    ∃ Q : Budget ν z Δ, Q.C = C ∧ Q.M = M ∧ Q.T = T := by
  obtain ⟨Q,hC',hM,hT⟩ := budget_at (h.control hg) hC hc.general ht
  exact ⟨⟨Q.C,Q.M,Q.T,Q.η,h,hg,Q.capacity.original,Q.large,Q.total,Q.leak,Q.small,Q.tiny⟩,
    hC',hM,hT⟩

theorem budget_for (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (T : ℝ) :
    ∃ Q : Budget ν z Δ, Q.M * |T| ≤ Q.T := by
  obtain ⟨M,hc⟩ := Ring.exists_capacity h 256 (by norm_num)
  obtain ⟨Q,_,hm,ht⟩ := budget h hg le_rfl hc (mul_nonneg hc.1.le (abs_nonneg T))
  exact ⟨Q, by rw [hm,ht]⟩

theorem steps {M T : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ M * |T / n| ≤ 1/16 ∧ (n : ℝ) * (M * |T / n|) = M * |T| := by
  have hs := Metric.tendsto_nhds.mp (tendsto_const_div_atTop_nhds_zero_nat T)
    _ (div_pos (by norm_num : (0:ℝ) < 1/16) hM)
  filter_upwards [eventually_gt_atTop 0, hs] with n hn ht
  rw [Real.dist_eq, sub_zero] at ht
  refine ⟨hn, (le_div_iff₀' hM).mp ht.le, ?_⟩
  rw [abs_div, Nat.abs_cast, mul_left_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
