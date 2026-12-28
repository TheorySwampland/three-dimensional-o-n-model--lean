module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Aligned

/-!
# Comparison of aligned and free boxes

The same aligned boundary controls the expectation at every site in
an inner box. Summing those expectations before taking the square root
keeps the full volume of that box in the normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

open Construction.WallGate (Cost cube_aligned)

variable {C : ℝ}

/-- Place the smaller box around a specified lattice site. -/
theorem move_subset (hx : x ∈ box k) {s : ℕ} (h : k + s ≤ r) :
    move x (box s) ⊆ box r := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box r
  rw [mem_box_norm]
  exact (norm_add_le _ _).trans ((add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hz)).trans
    (by exact_mod_cast h))

theorem inside (hx : x ∈ box k) (hk : 0 < k) (hr : 5 * k ≤ r) :
    arm betaChi (box (r - 1)) 0 ≤ arm betaChi (box (4 * k - 1)) x := by
  rw [← arm_translate betaChi _ x]
  refine arm_antitone NonGaussian.Threshold.betaChi_pos.le ?_ (Cut.box_subset (by omega) hx)
  intro y hy
  have hm : y - x ∈ box (r - 1) := by
    rw [mem_box_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp hx)).trans ?_)
    exact_mod_cast (show 4 * k - 1 + k ≤ r - 1 by omega)
  simpa using (mem_move x _).mpr hm

theorem compare (hc : Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C)
    (hC : 0 < C) (hk : 0 < k) (hr : 5 * k ≤ r) :
    (box k).card * arm betaChi (box (r - 1)) 0 ≤
      C * ∫ σ, |signal k σ| ∂(freeCube k).toMeasure := by
  let μ := XY.plusLaw betaChi (box (4 * k - 1))
  have he : (∫ σ, signal k σ ∂μ.toMeasure) =
      ∑ x ∈ box k, arm betaChi (box (4 * k - 1)) x := by
    simp only [signal, sum_inner, arm]
    exact integral_finsetSum _ fun x _ =>
      ((continuous_spin 2 x).inner continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hl : (box k).card * arm betaChi (box (r - 1)) 0 ≤
      ∫ σ, signal k σ ∂μ.toMeasure := by
    rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hx => inside hx hk hr
  exact hl.trans ((le_abs_self _).trans (abs_integral_le_integral_abs.trans
    (cube_aligned hc hC hk (continuous_signal k) (signal_dependsOn k))))

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
