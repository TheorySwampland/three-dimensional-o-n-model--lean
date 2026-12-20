module

public import ONModel3D.StatisticalMechanics.LeeYang.Potential

/-! Bond and one-coordinate penalty energies, continuity/cone-source.md,
lines 69–83 and 102–103. The two endpoints may coincide. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ+}

theorem projection_single (i : I) (j : Fin N) (σ : I → Spin N) :
    projection (Pi.single i 1) j σ = (σ i).val j := by
  simp [projection, Pi.single_apply, ite_mul]

theorem energy_edge (i k : I) (σ : I → Spin N) :
    energy (Pi.single i 1 + Pi.single k 1) (fun _ => 1) σ =
      2 + 2 * ⟪(σ i).val, (σ k).val⟫_ℝ := by
  have he (j : Fin N) :
      projection (Pi.single i 1 + Pi.single k 1) j σ = ((σ i).val + (σ k).val) j := by
    rw [PiLp.add_apply, ← projection_single i, ← projection_single k]
    simp only [projection, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [energy, he, one_mul, ← EuclideanSpace.real_norm_sq_eq, norm_add_sq_real,
    norm_eq_of_mem_sphere, one_pow]
  rw [add_right_comm, one_add_one_eq_two]

theorem energy_pin (i : I) (j : Fin N) (σ : I → Spin N) :
    energy (Pi.single i 1) (fun r => if r = j then 0 else 1) σ =
      1 - (bias i j σ)^2 := by
  rw [eq_sub_iff_add_eq, energy, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [projection_single, ite_true, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, bias]
  calc
    _ = (∑ r ∈ Finset.univ.erase j, ((σ i).val r)^2) + ((σ i).val j)^2 := by
      refine congrArg (· + ((σ i).val j)^2) (Finset.sum_congr rfl fun r hr => ?_)
      rw [ite_eq_right (Finset.mem_erase.mp hr).1, one_mul]
    _ = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ j), ← EuclideanSpace.real_norm_sq_eq,
        norm_eq_of_mem_sphere, one_pow]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
