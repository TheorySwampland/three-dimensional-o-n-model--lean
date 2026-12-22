module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
import MaximalCorrelation.TwoBlock

/-! Axial comparison and midpoint log convexity for the dot product.
The site and bond mirrors are both needed for integer midpoints with
arbitrary parity. See infrared/scale.md (3) and ratio/record.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (spinSignal spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The full spin correlation at distance r on the first coordinate axis. -/
def axial (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : ℝ :=
  twoPoint ν (Pi.single 0 (r : ℤ))

theorem reflected (hν : IsFreeBoundaryState betaChi ν) :
    IsReflectionPositiveState ν.toMeasure ∧ Critical.IsSpinSymmetric ν ∧
      Critical.HasPositiveSpinMoments ν := by
  have h := state_of_free hν
  exact PhaseDiagram.Threshold.signed_input h.pos h.zero h.stationary h.gibbs

theorem axial_nonneg (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    0 ≤ axial ν r := twoPoint_nonneg hν _

private theorem mirror_sub (x : Site) (i : Fin 3) (k : ℤ) :
    x - (Normal.axis i).mirror k x = Pi.single i (2 * x i - k) := by
  rw [Normal.axis_mirror]
  funext j
  by_cases h : j = i
  · subst j
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

/-- Reflect the two sites separately in a plane lying between them. -/
theorem twoPoint_sq_le_mirror (hν : IsFreeBoundaryState betaChi ν)
    (x : Site) (i : Fin 3) {k : ℤ} (hk : 0 ≤ k) (hx : k ≤ 2 * x i) :
    twoPoint ν x ^ 2 ≤
      twoPoint ν (Pi.single i (2 * x i - k)) * twoPoint ν (Pi.single i k) := by
  obtain ⟨hr,hs,_⟩ := reflected hν
  let n := Normal.axis i
  have h0 : Set.MapsTo (n.mirror k) {(0 : Site)} {z | k ≤ n.ht z} := by
    rintro y (rfl : y = 0)
    change k ≤ n.ht (n.mirror k 0)
    rw [n.ht_mirror,map_zero]
    omega
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton 0) h0 (spinSignal_local ν 0 x) (spinSignal_local ν 0 0)
  change covariance (spinSignal 0 x) (spinSignal 0 0) ν.toMeasure ^ 2 ≤
    covariance (spinSignal 0 x) (spinSignal 0 (n.mirror k x)) ν.toMeasure *
    covariance (spinSignal 0 0) (spinSignal 0 (n.mirror k 0)) ν.toMeasure at h
  simp only [hs.covariance_signal hr.stationary,n,mirror_sub] at h
  simp only [sub_zero,Pi.zero_apply,mul_zero,zero_sub,Pi.single_neg,
    spinTwoPoint_neg hr.stationary] at h
  exact h

theorem axial_antitone (hν : IsFreeBoundaryState betaChi ν) : Antitone (axial ν) := by
  obtain ⟨hr,hs,_⟩ := reflected hν
  have h := (Normal.axis 0).pair_antitone hr (k := 0) (Set.finite_singleton (0 : Site))
    (Set.singleton_subset_iff.mpr (show (0 : ℤ) ≤ (Normal.axis 0).ht 0 by simp))
    (spinSignal_local ν 0 0)
  intro r s hrs
  have he := h hrs
  simp only [hs.pair_signal hr.stationary,mirror_sub] at he
  simp only [Pi.zero_apply,mul_zero,zero_sub,neg_neg] at he
  exact he

theorem axial_logConvex (hν : IsFreeBoundaryState betaChi ν) (m n : ℕ) :
    axial ν (m+n) ^ 2 ≤ axial ν m * axial ν (m+2*n) := by
  have h := twoPoint_sq_le_mirror hν (Pi.single 0 ((m+n : ℕ) : ℤ)) 0
    (Int.natCast_nonneg m) (by rw [Pi.single_eq_same]; omega)
  rw [Pi.single_eq_same,show (2 : ℤ) * ↑(m+n) - m = ↑(m+2*n) by omega,mul_comm] at h
  exact h

theorem axial_eq (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (r : ℕ) :
    twoPoint ν (Pi.single i (r : ℤ)) = axial ν r := by
  have hc : Critical.HasCubicSymmetry ν := (reflected hν).1.cubic
  have he : (fun j => (Pi.single i (r : ℤ) : Site) (Equiv.swap 0 i j)) =
      Pi.single 0 (r : ℤ) := by
    funext j
    by_cases h : j = 0
    · simp [h]
    have hj : Equiv.swap 0 i j ≠ i :=
      fun e => h ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_left 0 i).symm))
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne h]
  have h := hc.twoPoint.1 (Pi.single i (r : ℤ)) i
  rw [he] at h
  exact h.symm

theorem twoPoint_le_axial (hν : IsFreeBoundaryState betaChi ν) (x : Site) (i : Fin 3) :
    twoPoint ν x ≤ axial ν (x i).natAbs := by
  have ha (y : Site) (hy : 0 ≤ y i) : twoPoint ν y ≤ axial ν (y i).natAbs := by
    have h := twoPoint_sq_le_mirror hν y i hy (by omega)
    rw [show 2 * y i - y i = y i by ring,← sq] at h
    rw [← axial_eq hν i,Int.natCast_natAbs,abs_of_nonneg hy]
    exact le_of_sq_le_sq h (twoPoint_nonneg hν _)
  rcases le_total 0 (x i) with h | h
  · exact ha x h
  · have he := ha (-x) (by simpa)
    rw [twoPoint_eq,spinTwoPoint_neg (state_of_free hν).stationary,Pi.neg_apply,
      Int.natAbs_neg] at he
    exact he

theorem twoPoint_le_axial_of_notMem (hν : IsFreeBoundaryState betaChi ν)
    {x : Site} {r : ℕ} (hx : x ∉ box r) : twoPoint ν x ≤ axial ν r := by
  obtain ⟨i,hi⟩ : ∃ i, r < (x i).natAbs := by
    by_contra! h
    exact hx (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by specialize h i; omega))
  exact (twoPoint_le_axial hν x i).trans (axial_antitone hν hi.le)

theorem axial_upper (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 0 < r) :
    axial ν r ≤ Critical.pointDecayConstant * boxSum ν r / (r : ℝ)^3 := by
  obtain ⟨h,hσ,_⟩ := reflected hν
  refine Critical.spinTwoPoint_decay h hσ (twoPoint_nonneg hν) hr ?_
  simpa using QFTInfra.LatticeMaximalCorrelation.coord_le_dist_zero
    (Pi.single 0 (r : ℤ)) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
end
