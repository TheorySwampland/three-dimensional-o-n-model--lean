module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Leg.Near
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! The part of the magnetic window away from the double charge.
Two transverse reflections suffice here. The weaker sum of two
ordinary correlations can be summed over the whole window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {l R : ℕ} {x y : Site} {i : Fin 3} {D : Finset Site}

theorem far_point (hν : IsFreeBoundaryState β ν) (hxy : l ≤ (y i-x i).natAbs)
    {u : Site} (hu : u-x ∉ box (l/2)) :
    Bridge.fourPoint ν x x y u ≤ 4 * Real.sqrt (Charge.axial ν (l/8)) *
      (Threshold.axial ν l + twoPoint ν (u-x)) := by
  have hy : 4*(l/8) ≤ ((y-x) i).natAbs := by rw [Pi.sub_apply]; omega
  have hv : ∃ j, 4*(l/8) ≤ ((u-x) j).natAbs := by
    rw [Pressure.box_mem_iff] at hu
    push Not at hu
    obtain ⟨j,hj⟩ := hu
    exact ⟨j,by omega⟩
  have hm : twoPoint ν (y-x) ≤ Threshold.axial ν l :=
    (Threshold.twoPoint_le_axial hν (y-x) i).trans (Threshold.axial_antitone hν hxy)
  rw [free_unique hν Threshold.free_boundary] at hm ⊢
  rw [Residence.fourPoint_center]
  exact (Residence.point_bound ⟨i,hy⟩ hv).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hm _) (by positivity))

private theorem sum_row (hν : IsFreeBoundaryState β ν) {B : ℝ} (hR : 0 < R)
    (hb : ∀ r : ℕ, 0 < r → ∀ x y : Site,
      (∑ z ∈ box r, twoPoint ν (x-(y+z))) ≤ B * boxSum ν r) (x : Site)
    (hD : D ⊆ box R) :
    (∑ u ∈ D, twoPoint ν (u-x)) ≤ B * boxSum ν R := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hD
    (fun _ _ _ => Threshold.twoPoint_nonneg hν _)).trans ?_
  have h := hb R hR x 0
  simp only [zero_add] at h
  exact (Finset.sum_congr rfl fun u _ => by rw [← neg_sub x u,Threshold.twoPoint_neg hν]).trans_le h

theorem far_leg (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l R : ℕ, 0 < l → l ≤ R → R ≤ M*l →
      ∀ (x y : Site) (i : Fin 3), l ≤ (y i-x i).natAbs →
      ∀ D : Finset Site, D ⊆ box R → (∀ u ∈ D, u-x ∉ box (l/2)) →
      Charge.weight ν R * (∑ u ∈ D, Bridge.fourPoint ν x x y u) ≤
        C * Real.sqrt (magnetic ν R) * Real.sqrt (harmonic ν R) := by
  obtain ⟨A,hA,ha⟩ := magnetic_axis hν M
  obtain ⟨B,hB,hb⟩ := magnetic_sum hν
  obtain ⟨H,hH,hh⟩ := axial_eighth hν M
  refine ⟨4*H*(A+B)*Real.sqrt 8, by positivity,
    fun l R hl hr hd x y i hxy D hD hu => ?_⟩
  have hX := Threshold.boxSum_pos hν R
  have hw := Charge.weight_pos hν R
  have hg : (∑ _u ∈ D, Threshold.axial ν l) ≤ A * boxSum ν R := by
    have hv : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card hD)) (ha l R hl hr hd)
      (Threshold.twoPoint_nonneg hν _) hv.le).trans_eq ?_
    unfold magnetic
    field_simp
  have hs := Finset.sum_le_sum (s := D) fun u h => far_point hν hxy (hu u h)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hsum := (add_le_add hg (sum_row hν (hl.trans_le hr) hb x hD)).trans_eq (add_mul A B _).symm
  calc
    _ ≤ Charge.weight ν R * (4 * Real.sqrt (Charge.axial ν (l/8)) *
        ((A+B)*boxSum ν R)) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hw.le
    _ = 4 * (A+B) * Real.sqrt (Charge.axial ν (l/8)) *
        (Charge.weight ν R * boxSum ν R) := by ring
    _ ≤ 4 * (A+B) * (H * Real.sqrt (harmonic ν R)) *
        (Real.sqrt 8 * Real.sqrt (magnetic ν R)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hh l R hr hd) (by positivity))
        (weight_sum_le hν R) (by positivity) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
