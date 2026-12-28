module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Wall

/-!
# No contact mass on the coarse pin lattice

A uniform little-o estimate in the axial direction gives vanishing
displacement mass. A bounded inner cube accounts for the contact term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open NonGaussian StatisticalMechanics
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem near_threshold {C ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → C ≤ ε / 2 * (q : ℝ)^2 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (C / (ε/2))
  refine ⟨max 1 Q, ?_⟩
  intro q hq
  have h₁ : 1 ≤ (q : ℝ) := by exact_mod_cast (le_max_left 1 Q).trans hq
  have h₂ := (div_lt_iff₀' (half_pos hε)).mp
    (hQ.trans_le (Nat.cast_le.mpr ((le_max_right 1 Q).trans hq)))
  exact h₂.le.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h₁ (by decide : (2 : ℕ) ≠ 0)) (half_pos hε).le)

theorem SmallAxis.zeroMass (h : SmallAxis ν)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ZeroMass ν (H ν) := by
  intro ε hε
  obtain ⟨N, hN, hn⟩ := h.decay hν ht (show 0 < ε / 208 by positivity)
  obtain ⟨C, hC, hc⟩ := pair_decay hν ht
  obtain ⟨Q, hQ⟩ := near_threshold (C := C * (26 * ((N:ℝ)+1)^2)) hε
  refine ⟨max N Q, by omega, ?_⟩
  intro s q hs hq
  have h₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hnear : (∑ i ∈ box N, D ν s i) ≤ ε / 2 * (q : ℝ)^2 := by
    refine (Finset.sum_le_sum (g := fun i => C * contactWeight i) (fun i _ => ?_)).trans ?_
    · rw [contactWeight, ← div_eq_mul_inv]
      exact (le_abs_self _).trans (hc s hs i)
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (contactWeight_box N) hC.le).trans (hQ q (by omega))
  have hfar : (∑ i ∈ box q \ box N, D ν s i) ≤ ε / 2 * (q : ℝ)^2 := by
    refine (Finset.sum_le_sum (g := fun i => ε / 208 * contactWeight i)
      (fun i hi => hn _ hs i (Finset.mem_sdiff.mp hi).2)).trans ?_
    rw [← Finset.mul_sum]
    have hm := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset : box q \ box N ⊆ box q)
      (fun i _ _ => contactWeight_nonneg i)).trans (contactWeight_box _)
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε / 208)).trans ?_
    have hr := pow_le_pow_left₀ (by positivity : 0 ≤ (q:ℝ)+1)
      (show (q:ℝ) + 1 ≤ 2 * q by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left hr hε.le]
  change ∑ i ∈ box q, D ν s i ≤ _
  rw [← Finset.sum_sdiff (Critical.Cut.box_subset (by omega : N ≤ q))]
  linarith only [hnear, hfar]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
