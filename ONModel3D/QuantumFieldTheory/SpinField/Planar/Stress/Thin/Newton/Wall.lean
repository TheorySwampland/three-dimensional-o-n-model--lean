module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Axis

/-!
# From the axial estimate to all displacements

For two identical pin blocks the middle reflection has the same
axial displacement on both sides. Its Cauchy bound recovers the
pointwise estimate at every point of the cube wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open NonGaussian StatisticalMechanics ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ} {i : Site}


private theorem coordinate (i : Site) : ∃ (j : Fin 3) (q : ℕ), ‖i‖ = q ∧
    (i j = q ∨ i j = -(q : ℤ)) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun j => ‖i j‖₊)
  refine ⟨j, (i j).natAbs, ?_, Int.natAbs_eq_iff.mp rfl⟩
  rw [Pi.norm_def, hj, coe_nnNorm, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

private theorem flip_difference (i : Site) (j : Fin 3) :
    (Normal.axis j).mirror (i j) i - i = (Normal.axis j).mirror (-(i j)) 0 := by
  rw [Normal.axis_mirror, Normal.axis_mirror]
  funext k
  by_cases hk : k = j <;> simp [QFTInfra.LatticeMaximalCorrelation.axisReflection, hk]

theorem covariance_le_axis (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : 1 ≤ s) (j : Fin 3) (hq : 1 ≤ q)
    (hj : i j = q ∨ i j = -(q : ℤ)) : D ν s i ≤ D ν s (Pi.single 0 (q:ℤ)) := by
  let n := Normal.axis j
  let k : ℤ := (64*s : ℕ) * (i j)
  have hc : n.ht (center s i) = 2 * k := by
    rw [Normal.axis_ht]
    simp [center, k]
  have h₀ : n.ht (center s 0) = 0 := by simp
  have hq' : (64 : ℝ) * s ≤ 64 * s * q := by
    exact_mod_cast Nat.le_mul_of_pos_right (64*s) hq
  have hh : covariance (H ν s 0) (H ν s i) ν.toMeasure ^ 2 ≤
      covariance (H ν s 0) (fun σ => H ν s 0 (σ ∘ n.mirror k)) ν.toMeasure *
        covariance (H ν s i) (fun σ => H ν s i (σ ∘ n.mirror k)) ν.toMeasure := by
    rcases hj with h | h
    · rw [covariance_comm (H ν s 0) (H ν s i), mul_comm]
      refine n.covariance_sq_le_of_separated (Threshold.reflected hν).1 k ?_ ?_
        (H_local ν s i) (H_local ν s 0)
      · rw [hc]
        dsimp only [k]
        rw [h]
        push_cast
        linarith
      · rw [h₀]
        dsimp only [k]
        rw [h]
        push_cast
        linarith
    · refine n.covariance_sq_le_of_separated (Threshold.reflected hν).1 k ?_ ?_
        (H_local ν s 0) (H_local ν s i)
      · rw [h₀]
        dsimp only [k]
        rw [h]
        push_cast
        linarith
      · rw [hc]
        dsimp only [k]
        rw [h]
        push_cast
        linarith
  have he (x : Site) : (fun σ => H ν s x (σ ∘ n.mirror k)) = H ν s (n.mirror (i j) x) :=
    funext (H_mirror hν s x n (i j))
  rw [he, he, ← D_covariance, ← D_covariance, ← D_sub_covariance hν, flip_difference,
    D_coarse_mirror hν s q j hj,
    D_coarse_mirror hν s q j (k := -(i j)) (by omega), ← sq] at hh
  exact (sq_le_sq₀ (D_nonneg hν ht hs i) (D_nonneg hν ht hs _)).mp hh

/-- Uniform decay in every direction, with the near-origin regularization
of the lattice contact weight. -/
theorem SmallAxis.decay (h : SmallAxis ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) {a : ℝ} (ha : 0 < a) :
    ∃ Q : ℕ, 4 ≤ Q ∧ ∀ s : ℕ, 1 ≤ s → ∀ i : Site, i ∉ box Q →
      D ν s i ≤ a * contactWeight i := by
  obtain ⟨Q, hQ, hb⟩ := h (a / 2) (half_pos ha)
  refine ⟨Q, hQ, ?_⟩
  intro s hs i hi
  obtain ⟨j, q, he, hj⟩ := coordinate i
  rw [mem_box_norm, he] at hi
  have hq : Q ≤ q := Nat.cast_le.mp (le_of_not_ge hi)
  have hp : 1 ≤ q := by omega
  refine (covariance_le_axis hν ht hs j hp hj).trans ((hb s q hs hq).trans ?_)
  rw [contactWeight, he, ← div_eq_mul_inv, div_div]
  have hr : 1 ≤ (q : ℝ) := by exact_mod_cast hp
  have hr' := zero_lt_one.trans_le hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hr ha.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
