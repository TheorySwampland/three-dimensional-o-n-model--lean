module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Signal
import MaximalCorrelation.TwoBlock

/-! Reflection positivity of the real second harmonic gives a decreasing
axial function and upper bounds at every site. Both sorts of axial mirror
are used, so that no parity restriction occurs in the midpoint estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def axial (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : ℝ :=
  kernel ν (Pi.single 0 (r : ℤ))

theorem axial_nonneg (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    0 ≤ axial ν r := kernel_nonneg hν _

theorem kernel_cubic (hν : IsFreeBoundaryState betaChi ν)
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Site) :
    kernel ν (signedPermutation π ε x) = kernel ν x := by
  have h := (Threshold.reflected hν).1.cubic π ε hε
  have ht : signedPermutation π ε 0 = 0 := by ext; simp [signedPermutation]
  have hc := continuous_dipole x 0
  have he := integral_map h.aemeasurable hc.aestronglyMeasurable
  rw [h.map_eq] at he
  simp only [Function.comp_apply,ht] at he
  exact he.symm

theorem axial_eq (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) (r : ℕ) :
    kernel ν (Pi.single i (r : ℤ)) = axial ν r := by
  have he : signedPermutation (Equiv.swap 0 i) 1 (Pi.single i (r : ℤ)) =
      Pi.single 0 (r : ℤ) := by
    funext j
    simp only [signedPermutation,Pi.one_apply,one_mul]
    by_cases h : j = 0
    · simp [h]
    have hj : Equiv.swap 0 i j ≠ i :=
      fun e => h ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_left 0 i).symm))
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne h]
  exact (kernel_cubic hν (Equiv.swap 0 i) 1 (fun _ => .inl rfl) _).symm.trans
    (congrArg (kernel ν) he)

private theorem mirror_sub (x : Site) (i : Fin 3) (k : ℤ) :
    x - (Normal.axis i).mirror k x = Pi.single i (2 * x i - k) := by
  rw [Normal.axis_mirror]
  funext j
  by_cases h : j = i
  · subst j
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

theorem kernel_sq_le_mirror (hν : IsFreeBoundaryState betaChi ν)
    (x : Site) (i : Fin 3) {k : ℤ} (hk : 0 ≤ k) (hx : k ≤ 2 * x i) :
    kernel ν x ^ 2 ≤
      kernel ν (Pi.single i (2 * x i - k)) * kernel ν (Pi.single i k) := by
  have hr := (Threshold.reflected hν).1
  let n := Normal.axis i
  have h0 : Set.MapsTo (n.mirror k) {(0 : Site)} {z | k ≤ n.ht z} := by
    rintro y (rfl : y = 0)
    change k ≤ n.ht (n.mirror k 0)
    rw [n.ht_mirror,map_zero]
    omega
  have h := (n.mirror_positive hr k).covariance_sq_le_of_opposite
    (n.mirror_preserving hr k) (n.mirror_involutive k)
    (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
    (Set.finite_singleton 0) h0 (realHarmonic_local ν x) (realHarmonic_local ν 0)
  change covariance (realHarmonic x) (realHarmonic 0) ν.toMeasure ^ 2 ≤
    covariance (realHarmonic x) (realHarmonic (n.mirror k x)) ν.toMeasure *
    covariance (realHarmonic 0) (realHarmonic (n.mirror k 0)) ν.toMeasure at h
  simp only [covariance_realHarmonic hν,n,mirror_sub] at h
  simp only [sub_zero,Pi.zero_apply,mul_zero,zero_sub,Pi.single_neg,kernel_neg hν] at h
  linarith only [h]

theorem axial_antitone (hν : IsFreeBoundaryState betaChi ν) : Antitone (axial ν) := by
  have hr := (Threshold.reflected hν).1
  have h := (Normal.axis 0).pair_antitone hr (k := 0) (Set.finite_singleton (0 : Site))
    (Set.singleton_subset_iff.mpr (show (0 : ℤ) ≤ (Normal.axis 0).ht 0 by simp))
    (realHarmonic_local ν 0)
  have he (j : ℕ) : (Normal.axis 0).pair ν.toMeasure 0 (realHarmonic 0) (realHarmonic 0) j =
      axial ν j / 2 := by
    change covariance (realHarmonic 0) (realHarmonic ((Normal.axis 0).mirror (0-j) 0))
      ν.toMeasure = _
    rw [covariance_realHarmonic hν,mirror_sub,Pi.zero_apply,mul_zero,zero_sub,zero_sub,neg_neg]
    rfl
  intro r s hrs
  have hl := h hrs
  rw [he,he] at hl
  linarith only [hl]

theorem axial_logConvex (hν : IsFreeBoundaryState betaChi ν) (m n : ℕ) :
    axial ν (m+n) ^ 2 ≤ axial ν m * axial ν (m+2*n) := by
  have h := kernel_sq_le_mirror hν (Pi.single 0 ((m+n : ℕ) : ℤ)) 0
    (Int.natCast_nonneg m) (by rw [Pi.single_eq_same]; omega)
  rw [Pi.single_eq_same,show (2 : ℤ) * ↑(m+n) - m = ↑(m+2*n) by omega,mul_comm] at h
  exact h

theorem kernel_le_axial (hν : IsFreeBoundaryState betaChi ν) (x : Site) (i : Fin 3) :
    kernel ν x ≤ axial ν (x i).natAbs := by
  have ha (y : Site) (hy : 0 ≤ y i) : kernel ν y ≤ axial ν (y i).natAbs := by
    have h := kernel_sq_le_mirror hν y i hy (by omega)
    rw [show 2 * y i - y i = y i by ring,← sq] at h
    rw [← axial_eq hν i,Int.natCast_natAbs,abs_of_nonneg hy]
    exact le_of_sq_le_sq h (kernel_nonneg hν _)
  rcases le_total 0 (x i) with h | h
  · exact ha x h
  · have he := ha (-x) (by simpa)
    rw [kernel_neg hν,Pi.neg_apply,Int.natAbs_neg] at he
    exact he

theorem kernel_le_axial_sup (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    kernel ν x ≤ axial ν (Finset.univ.sup fun i => (x i).natAbs) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natAbs)
  rw [hi]
  exact kernel_le_axial hν x i

theorem kernel_le_axial_of_notMem (hν : IsFreeBoundaryState betaChi ν)
    {x : Site} {r : ℕ} (hx : x ∉ box r) : kernel ν x ≤ axial ν r := by
  obtain ⟨i,hi⟩ : ∃ i, r < (x i).natAbs := by
    by_contra! h
    exact hx (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (by specialize h i; omega))
  exact (kernel_le_axial hν x i).trans (axial_antitone hν hi.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
