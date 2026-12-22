module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Axis

/-! An inward move of an axial or diagonal plane. At each step the
mirror of the unused near leg is at macroscopic distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D : ℕ} {v y : Site} {c : ℤ}

private theorem plane (hν : IsFreeBoundaryState betaChi ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ)
    (n : Normal) (k : ℤ) (hl : (Charge.latticeFold n k).Lattice)
    (hk : 0 ≤ k) (hv : k ≤ n.ht v) (hp : (D:ℤ) ≤ 8*(n.mirror k v) 0)
    (hy : (D:ℤ) ≤ 8*(n.mirror k (-y)) 0) :
    fourPoint ν 0 0 v (-y) ≤ fourPoint ν 0 0 (n.mirror k v) (-y) + loss ν ρ i D := by
  have hs : (Charge.latticeFold n k).commonSide 0 (n.mirror k v) := by
    left
    simp only [Charge.latticeFold,map_zero,n.ht_mirror]
    omega
  have ht := move_far hν hi hD hd ρ n k hl hs (norm_lower hp) (norm_lower hy)
  rwa [n.mirror_mirror] at ht

theorem axis_step (hν : IsFreeBoundaryState betaChi ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    (hv : (D:ℤ) ≤ 2*v 0) (hc : 0 ≤ c) (hs : 32*c ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (axisReflection 0 (2*v 0-c) v) (-y) + loss ν ρ i D := by
  have ht := hy.coord hd 0
  have hn := neg_le_abs (y 0)
  rw [← Normal.axis_mirror]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_axis 0 _) (by omega) ?_ ?_ ?_
  · rw [Normal.axis_ht]; omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self]
    omega
  · simp only [Normal.axis_mirror,axisReflection,Function.update_self,Pi.neg_apply]
    omega

theorem diagonal_step (hν : IsFreeBoundaryState betaChi ν)
    (hi : 5 ≤ i) (hD : 0 < D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (hy : Inner i y)
    {j : Fin 3} (hj : 0 ≠ j) (hv : (D:ℤ) ≤ 2*v 0) (hv' : 0 ≤ v j)
    (hc : 0 ≤ c) (hs : 32*c ≤ D) :
    fourPoint ν 0 0 v (-y) ≤
      fourPoint ν 0 0 (diagonalReflection 0 j 1 (v 0+v j-c) v) (-y) + loss ν ρ i D := by
  have ht := hy.coord hd j
  have hn := neg_le_abs (y j)
  rw [← Normal.diag_mirror _ _ hj _ (.inl rfl)]
  refine plane hν hi hD hd ρ _ _ (Charge.lattice_diagonal 0 j hj 1 (.inl rfl) _)
    (by omega) ?_ ?_ ?_
  · rw [Normal.diag_ht,one_mul]; omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul]
    omega
  · simp only [Normal.diag_mirror,diagonalReflection,ite_true,one_mul,Pi.neg_apply]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
