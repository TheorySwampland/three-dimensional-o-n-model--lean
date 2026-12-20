module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing

/-! The Green bound for sources on a real length scale. Rounding the
frequency cutoff upwards keeps the estimate uniform for all scales at
least one. The spin field normalization cancels the fifth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ+}

theorem cost_smul (a : ℝ) (f : Source N) : cost (a • f) = a^2 * cost f := by
  have hp : pair (a • laplace f) (a • f : Source N) =
      a * pair (laplace f) (a • f : Source N) :=
    map_smul (pairLinear (a • f : Source N)) a (laplace f)
  rw [cost, map_smul, hp]
  simp only [cost, pair, Finsupp.sum, Finsupp.smul_apply, inner_smul_right,
    ← Finset.mul_sum, sq, mul_assoc]

theorem potential_smul (a : ℝ) (n : ℕ) (f : Source N) :
    potential n (a • f) = a • potential n f := by
  simp only [potential, map_smul, ← Finset.smul_sum]
  rw [smul_comm]

theorem greenForm_smul (a : ℝ) (f : Source N) : greenForm (a • f) = a^2 * greenForm f := by
  refine tendsto_nhds_unique (tendsto_cost_potential (a • f)) ?_
  simpa only [potential_smul, cost_smul] using (tendsto_cost_potential f).const_mul (a^2)

theorem exists_greenForm_scale_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R D B : ℝ, 1 ≤ R → 0 ≤ D → 0 ≤ B → ∀ (N : ℕ+) (f : Source N),
      (∑ x ∈ f.support, ‖f x‖) ≤ D * R^3 * B →
      (∑ x ∈ f.support, ‖f x‖^2) ≤ D * R^3 * B^2 →
      greenForm f ≤ C * (D^2 + D) * R^5 * B^2 := by
  obtain ⟨C,hC,H⟩ := exists_greenForm_bound
  refine ⟨4*C,by positivity,?_⟩
  intro R D B hR hD hB N f h₁ h₂
  have hR' := zero_lt_one.trans_le hR
  have hceil : (⌈R⌉₊ : ℝ) ≤ 2*R :=
    (Nat.ceil_lt_add_one hR'.le).le.trans (by linarith)
  refine (H ⌈R⌉₊ (Nat.ceil_pos.mpr hR') N f).trans ?_
  calc
    _ ≤ 4*C/R * (D*R^3*B)^2 + C*(2*R)^2 * (D*R^3*B^2) := by
      apply add_le_add
      · exact mul_le_mul (div_le_div₀ (by positivity) (by linarith) hR' (Nat.le_ceil R))
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h₁ 2)
          (sq_nonneg _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2) hC.le) h₂
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem exists_greenForm_normalized_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R D B : ℝ, 1 ≤ R → 0 ≤ D → 0 ≤ B → ∀ (N : ℕ+) (f : Source N),
      (∑ x ∈ f.support, ‖f x‖) ≤ D * R^3 * B →
      (∑ x ∈ f.support, ‖f x‖^2) ≤ D * R^3 * B^2 →
      greenForm ((R ^ (-(5 : ℝ)/2)) • f) ≤ C * (D^2 + D) * B^2 := by
  obtain ⟨C,hC,H⟩ := exists_greenForm_scale_bound
  refine ⟨C,hC,?_⟩
  intro R D B hR hD hB N f h₁ h₂
  have hR' := zero_lt_one.trans_le hR
  rw [greenForm_smul, ← Real.rpow_mul_natCast hR'.le,
    show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hR'.le, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (H R D B hR hD hB N f h₁ h₂) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
