module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison

/-! Consequences of the charge position bound on comparable scales.
The upper estimate requires only a lower distance cutoff. At a regular
radius, midpoint log convexity propagates the lower estimate to any
fixed multiple of the outer box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r R L : ℕ} {ε C : ℝ}

theorem kernel_le_one (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    kernel ν x ≤ 1 := by
  have hz : axial ν 0 = 1 := by simp [axial]
  exact (kernel_le_axial hν x 0).trans ((axial_antitone hν (Nat.zero_le _)).trans_eq hz)

theorem mass_le_card (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    mass ν R ≤ (box R).card := by
  simpa only [mass,nsmul_eq_mul,mul_one] using
    Finset.sum_le_card_nsmul (box R) (kernel ν) 1 (fun x _ => kernel_le_one hν x)

theorem axial_upper_of_le_mul (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hr : r ≤ R) (h : R ≤ L*r) :
    axial ν r ≤ 125 * (L : ℝ)^3 * (mass ν R / (box R).card) := by
  have hu := mean_le_of_card hν hr (Cube.card_le_mul hL h)
  rw [Nat.cast_pow] at hu
  rw [mul_assoc]
  exact (axial_upper hν r).trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem kernel_upper_of_scale (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) {x : Site} (h : R ≤ L * Finset.univ.sup fun i => (x i).natAbs) :
    kernel ν x ≤ 125 * (L : ℝ)^3 * (mass ν R / (box R).card) := by
  let r := Finset.univ.sup fun i => (x i).natAbs
  have hr : R ≤ L * min R r := by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le L)]
    exact le_min (Nat.le_mul_of_pos_left _ hL) h
  exact (kernel_le_axial_sup hν x).trans ((axial_antitone hν (min_le_right R r)).trans
    (axial_upper_of_le_mul hν hL (min_le_left R r) hr))

/-- The sum in a larger box is bounded by a cubic volume factor. -/
theorem mass_upper_of_scale (hν : IsFreeBoundaryState betaChi ν)
    (hL : 0 < L) (hr : r ≤ R) (h : R ≤ L*r) :
    mass ν R ≤ (1 + 125 * (L : ℝ)^3) * mass ν r := by
  have hs := Finset.sum_sdiff (f := kernel ν) (Critical.Cut.box_subset hr)
  change ∑ x ∈ box R \ box r, kernel ν x + mass ν r = mass ν R at hs
  have ht : ∑ x ∈ box R \ box r, kernel ν x ≤ (box R).card * axial ν r := by
    refine (Finset.sum_le_card_nsmul _ _ (axial ν r) fun x hx =>
      kernel_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (axial_nonneg hν r)
  have hc : ((box R).card : ℝ) ≤ (L : ℝ)^3 * (box r).card := by
    exact_mod_cast Cube.card_le_mul hL h
  have he : (box R).card * axial ν r ≤ 125 * (L : ℝ)^3 * mass ν r := by
    have hp : 0 < ((box r).card : ℝ) := Nat.cast_pos.mpr (Cube.card_pos r)
    refine (mul_le_mul hc (axial_upper hν r) (axial_nonneg hν r) (by positivity)).trans_eq ?_
    field_simp
  linarith only [he,hs,ht]

theorem mass_doubling (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    mass ν (2*r) ≤ 1001 * mass ν r := by
  convert mass_upper_of_scale hν (L := 2) (by decide) (r := r)
    (R := 2*r) (by omega) le_rfl using 1
  norm_num

theorem kernel_lower_regular (hν : IsFreeBoundaryState betaChi ν)
    (hε : 0 < ε) (hC : 1 ≤ C) (T : ℕ) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∀ R, L ≤ R → Regular (mass ν) ε C R →
      ∀ x ∈ box (T*R), c * (mass ν R / (box R).card) ≤ kernel ν x := by
  obtain ⟨L,hL,h⟩ := axial_lower_regular hν hε hC
  obtain ⟨c,hc,hc'⟩ := Threshold.propagate_lower (axial_nonneg hν) (axial_antitone hν)
    (axial_logConvex hν) (a := 1/2) (b := 125*(L : ℝ)^3) (by norm_num) (by positivity) (3*T*L)
  refine ⟨L,c,hL,hc,?_⟩
  intro R hR hreg x hx
  obtain ⟨r,_,hrR,hu,hlow⟩ := h R hR hreg
  have hp := div_pos (mass_pos hν R) (Nat.cast_pos.mpr (Cube.card_pos R) : 0 < ((box R).card : ℝ))
  have hh : 1/2 * (mass ν R / (box R).card) ≤ axial ν (2*r) := by
    rw [one_div,inv_mul_eq_div]
    exact hlow.trans (axial_antitone hν (by omega))
  have hk := hc' r _ hp (axial_upper_of_le_mul hν hL (by omega) hu) hh
  refine hk.trans (kernel_axis_le hν ((Cube.l1_le hx).trans ?_))
  calc
    3*(T*R) ≤ 3*(T*(L*r)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
