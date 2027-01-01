module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Scalar

/-! Recover covariance of the real normal rows by reduction of the same lifted point column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Recovery.Letter.Restart.Symmetry (Signed)
open scoped Matrix Classical

namespace Color

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {M : Signed (Fin 2) → Matrix κ κ ℝ} {N : Fin 2 → κ → ℝ} {W : Fin 2 → κ → J}

variable {R : Type} [CommRing R] [Algebra ℝ R] {π : R →ₐ[ℝ] J} {ρ : R →ₐ[ℝ] ℝ}
    {v : Fin 2 → κ → R} {c : ℝ}

structure Lift (N : Fin 2 → κ → ℝ) (W : Fin 2 → κ → J)
    (π : R →ₐ[ℝ] J) (ρ : R →ₐ[ℝ] ℝ) (v : Fin 2 → κ → R) (c : ℝ) : Prop where
  project : ∀ i j, π (v i j) = W i j
  base : ∀ i j, ρ (v i j) = c * N i j
  nonzero : c ≠ 0
  unit : ∀ z, ρ z ≠ 0 → IsUnit z

theorem Lift.basis [Nontrivial J] (h : Lift N W π ρ v c)
    (hw : Covariant M W) : Covariant M N := by
  intro g a i
  let z := (∑ j, M g i j • v (g.perm a) j) - g.sign a • v a i
  have hx : π z = 0 := by
    simp only [z,map_sub,map_sum,map_smul,h.project,hw g,sub_self]
  have hy : ρ z = 0 := by
    by_contra hn
    exact ((h.unit z hn).map π).ne_zero hx
  simp only [z,map_sub,map_sum,map_smul,h.base,smul_eq_mul,sub_eq_zero] at hy
  apply mul_left_cancel₀ h.nonzero
  simp only [smul_eq_mul,Finset.mul_sum]
  rw [mul_left_comm c]
  refine Eq.trans ?_ hy
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Lift.pivot (h : Lift N W π ρ v c) (hn : ∃ i, N 0 i ≠ 0) :
    IsUnit (pair N W 0 0) := by
  have he : π (pair N v 0 0) = pair N W 0 0 := by simp only [pair,map_sum,map_smul,h.project]
  rw [← he]
  apply IsUnit.map π
  apply h.unit
  have hb : ρ (pair N v 0 0) = c * ∑ j, N 0 j * N 0 j := by
    simp only [pair,map_sum,map_smul,h.base,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hb]
  refine mul_ne_zero h.nonzero ?_
  obtain ⟨i,hi⟩ := hn
  exact (Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩).ne'

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
