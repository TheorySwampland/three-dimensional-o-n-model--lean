module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Volume
public import MaximalCorrelation.Axis

/-! The coordinate and both diagonal families of mirrors preserve the
nearest-neighbor graph. Strict crossings occur only for an axial bond
mirror, and that bond is mapped to itself with the orientation reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection)

def latticeFold (n : Normal) (k : ℤ) : Bridge.Position.Fold Site where
  mirror := n.mirror k
  level x := n.ht x - k
  involutive := n.mirror_involutive k
  flip x := by rw [n.ht_mirror]; ring
  fixed x hx := by rw [Normal.mirror,sub_eq_zero.mp hx,sub_self,zero_smul,add_zero]

theorem lattice_axis (i : Fin 3) (k : ℤ) : (latticeFold (Normal.axis i) k).Lattice where
  step x j := by
    change (Normal.axis i).mirror k _ ∈ Directional.adjacent ((Normal.axis i).mirror k x)
    rw [Normal.axis_mirror,Directional.mem_adjacent]
    by_cases hj : j = i
    · subst j
      refine ⟨i,.inr ?_⟩
      funext l
      by_cases hl : l = i
      · subst l
        simp [axisReflection]
        ring
      · simp [axisReflection,hl]
    · refine ⟨j,.inl ?_⟩
      funext l
      by_cases hl : l = i
      · subst l
        simp [axisReflection,Ne.symm hj]
      · simp [axisReflection,hl]
  cross x j := by
    simp only [Bridge.Position.Fold.commonSide,latticeFold,Normal.axis_ht,Pi.add_apply]
    by_cases hj : i = j
    · subst j
      rw [Pi.single_eq_same]
      by_cases h : k = 2 * x i + 1
      · right
        rw [Normal.mirror,Normal.axis_ht,Normal.axis_v,h,
          show 2 * x i + 1 - 2 * x i = 1 by ring,one_smul]
      · left; omega
    · rw [Pi.single_eq_of_ne hj]
      left; omega

private theorem diagonal_step (i j : Fin 3) (h : i ≠ j) (ε : ℤ)
    (he : ε = 1 ∨ ε = -1) (k : ℤ) (x : Site) (d : Fin 3) :
    diagonalReflection i j ε k (x + Pi.single d 1) ∈
      Directional.adjacent (diagonalReflection i j ε k x) := by
  rw [Directional.mem_adjacent]
  by_cases hd : d = i
  · subst d
    refine ⟨j,?_⟩
    rcases he with rfl | rfl
    · right
      funext l
      by_cases hi : l = i
      · subst l; simp [diagonalReflection,h,h.symm]
      by_cases hj : l = j
      · subst l; simp [diagonalReflection,h.symm]; ring
      · simp [diagonalReflection,hi,hj]
    · left
      funext l
      by_cases hi : l = i
      · subst l; simp [diagonalReflection,h,h.symm]
      by_cases hj : l = j
      · subst l; simp [diagonalReflection,h.symm]; ring
      · simp [diagonalReflection,hi,hj]
  by_cases hd' : d = j
  · subst d
    refine ⟨i,?_⟩
    rcases he with rfl | rfl
    · right
      funext l
      by_cases hi : l = i
      · subst l; simp [diagonalReflection]; ring
      by_cases hj : l = j
      · subst l; simp [diagonalReflection,h,h.symm]
      · simp [diagonalReflection,hi,hj]
    · left
      funext l
      by_cases hi : l = i
      · subst l; simp [diagonalReflection]; ring
      by_cases hj : l = j
      · subst l; simp [diagonalReflection,h,h.symm]
      · simp [diagonalReflection,hi,hj]
  refine ⟨d,.inl ?_⟩
  funext l
  by_cases hi : l = i
  · subst l; simp [diagonalReflection,Ne.symm hd,Ne.symm hd']
  by_cases hj : l = j
  · subst l; simp [diagonalReflection,h.symm,Ne.symm hd,Ne.symm hd']
  · simp [diagonalReflection,hi,hj]

theorem lattice_diagonal (i j : Fin 3) (h : i ≠ j) (ε : ℤ)
    (he : ε = 1 ∨ ε = -1) (k : ℤ) :
    (latticeFold (Normal.diag i j h ε he) k).Lattice where
  step x d := by
    simp only [latticeFold,Normal.diag_mirror]
    exact diagonal_step i j h ε he k x d
  cross x d := by
    left
    simp only [Bridge.Position.Fold.commonSide,latticeFold,Normal.diag_ht,Pi.add_apply]
    by_cases hi : i = d
    · subst d
      rw [Pi.single_eq_same,Pi.single_eq_of_ne h.symm,add_zero]
      omega
    rw [Pi.single_eq_of_ne hi,add_zero]
    by_cases hj : j = d
    · subst d
      rw [Pi.single_eq_same]
      rcases he with rfl | rfl <;> omega
    rw [Pi.single_eq_of_ne hj,add_zero]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
