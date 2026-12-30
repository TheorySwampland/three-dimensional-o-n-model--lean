module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Vacuum
import UniqueCFT.Analysis.Modular.Generation.Motion

/-! The modular group of a pair of vectors acts in each of the four copies
separately. Copies in one column differ by a unitary cocycle of the
algebra, copies in one row by a cocycle of the commutant, and the last
copy carries the modular group of the second vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_commutant)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem eq_of_apply {N : VonNeumannAlgebra K} {v : K} (hc : Cyclic N.commutant v)
    {A B : K →L[ℂ] K} (hA : A ∈ N) (hB : B ∈ N) (h : A v = B v) : A = B := by
  refine ContinuousLinearMap.ext fun z => ?_
  refine congrFun (hc.equalizer A.continuous B.continuous (funext fun Y => ?_)) z
  change A (Y.val v) = B (Y.val v)
  have hY {T : K →L[ℂ] K} (hT : T ∈ N) : T (Y.val v) = Y.val (T v) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp Y.property T hT) v
  rw [hY hA, hY hB, h]

namespace Slot

variable (S : Slot H K) {M : VonNeumannAlgebra H} {ψ Ω : H} (h : Regular M ψ Ω)

/-- The modular group of the pair. -/
def flow (t : ℝ) : Motion K := unitary (S.space h) t

private theorem flow_image (t : ℝ) {T : K →L[ℂ] K} (hT : T ∈ S.rows M) :
    (S.flow h t).conjStarAlgEquiv T ∈ S.rows M := by
  have he : conjugate (S.flow h t) (S.rows M) = S.rows M := automorphism (S.cyclic h) (S.cyclic' h) t
  rw [← he, mem_conjugate, StarAlgEquiv.symm_apply_apply]
  exact hT

private theorem flow_image' (t : ℝ) {T : K →L[ℂ] K} (hT : T ∈ (S.rows M).commutant) :
    (S.flow h t).conjStarAlgEquiv T ∈ (S.rows M).commutant := by
  have he : conjugate (S.flow h t) (S.rows M) = S.rows M := automorphism (S.cyclic h) (S.cyclic' h) t
  rw [← he, conjugate_commutant, mem_conjugate, StarAlgEquiv.symm_apply_apply]
  exact hT

private theorem flow_apply (t : ℝ) (T : K →L[ℂ] K) (z : K) :
    S.flow h t (T z) = (S.flow h t).conjStarAlgEquiv T (S.flow h t z) := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A vector reached by a self-adjoint matrix from both sides stays fixed. -/
private theorem fixed {T T' : K →L[ℂ] K} (hT : T ∈ S.rows M) (hT' : T' ∈ (S.rows M).commutant)
    (ha : IsSelfAdjoint T) (ha' : IsSelfAdjoint T') (he : T (S.pair ψ Ω) = T' (S.pair ψ Ω)) (t : ℝ) :
    S.flow h t (T (S.pair ψ Ω)) = T (S.pair ψ Ω) :=
  motion_vacuum (S := S.space h) (selfAdjoint_mem hT ha _)
    (he ▸ UniqueCFT.Modular.commutant_le _ _ (selfAdjoint_mem hT' ha' _)) t

theorem flow_pair (t : ℝ) : S.flow h t (S.pair ψ Ω) = S.pair ψ Ω := by
  have hf := S.fixed h (one_mem _) (one_mem _) (IsSelfAdjoint.one _) (IsSelfAdjoint.one _) rfl t
  rwa [one_apply_eq_self] at hf

private theorem diagonal (i : Fin 2) :
    S.left i i 1 (S.pair ψ Ω) = S.right i i 1 (S.pair ψ Ω) := by
  rw [S.left_pair, S.right_pair]

private theorem flow_left (i : Fin 2) (t : ℝ) (z : K) :
    S.flow h t (S.left i i 1 z) = S.left i i 1 (S.flow h t z) := by
  have ha : IsSelfAdjoint (S.left i i 1 : K →L[ℂ] K) := by
    rw [IsSelfAdjoint, S.star_left, star_one]
  have ha' : IsSelfAdjoint (S.right i i 1 : K →L[ℂ] K) := by
    rw [IsSelfAdjoint, S.star_right, star_one]
  have hm : S.left i i 1 ∈ S.rows M := S.left_mem (one_mem _) i i
  rw [S.flow_apply h]
  refine DFunLike.congr_fun (eq_of_apply (S.cyclic' h) (S.flow_image h t hm) hm ?_) _
  have hf := S.flow_apply h t (S.left i i 1) (S.pair ψ Ω)
  rw [S.flow_pair h, S.fixed h hm (S.right_mem (one_mem _) i i) ha ha' (S.diagonal i)] at hf
  exact hf.symm

private theorem flow_right (i : Fin 2) (t : ℝ) (z : K) :
    S.flow h t (S.right i i 1 z) = S.right i i 1 (S.flow h t z) := by
  have ha : IsSelfAdjoint (S.left i i 1 : K →L[ℂ] K) := by
    rw [IsSelfAdjoint, S.star_left, star_one]
  have ha' : IsSelfAdjoint (S.right i i 1 : K →L[ℂ] K) := by
    rw [IsSelfAdjoint, S.star_right, star_one]
  have hm : S.right i i 1 ∈ (S.rows M).commutant := S.right_mem (one_mem _) i i
  have hc : Cyclic (S.rows M).commutant.commutant (S.pair ψ Ω) := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact S.cyclic h
  rw [S.flow_apply h]
  refine DFunLike.congr_fun (eq_of_apply hc (S.flow_image' h t hm) hm ?_) _
  have hf := S.flow_apply h t (S.right i i 1) (S.pair ψ Ω)
  rw [S.flow_pair h, ← S.diagonal i,
    S.fixed h (S.left_mem (one_mem _) i i) hm ha ha' (S.diagonal i)] at hf
  rw [← hf, S.diagonal i]

/-- The modular group in one copy. -/
def part (i k : Fin 2) (t : ℝ) : H →L[ℂ] H :=
  adjoint (S.put i k) ∘L (S.flow h t).toContinuousLinearEquiv.toContinuousLinearMap ∘L S.put i k

theorem flow_put (i k : Fin 2) (t : ℝ) (x : H) :
    S.flow h t (S.put i k x) = S.put i k (S.part h i k t x) := by
  have hp (z : K) : S.left i i 1 (S.right k k 1 z) = S.put i k (adjoint (S.put i k) z) := by
    conv_lhs => rw [← S.total z]
    simp only [map_sum, S.right_put, apply_ite (S.left i i 1), S.left_put, map_zero,
      one_apply_eq_self]
    fin_cases i <;> fin_cases k <;> simp
  have hx : S.left i i 1 (S.right k k 1 (S.put i k x)) = S.put i k x := by
    rw [hp, S.take_put, ite_eq_left ⟨rfl,rfl⟩]
  conv_lhs => rw [← hx, S.flow_left h, S.flow_right h, hp]
  rfl

theorem part_norm (i k : Fin 2) (t : ℝ) (x : H) : ‖S.part h i k t x‖ = ‖x‖ := by
  rw [← S.put_norm i k, ← S.flow_put h, LinearIsometryEquiv.norm_map, S.put_norm]

/-- Two copies in one column differ by an element of the algebra. -/
theorem exists_cocycle (t : ℝ) : ∃ w ∈ M, ∀ k x, S.part h 0 k t x = w (S.part h 1 k t x) := by
  let T := (S.flow h t).conjStarAlgEquiv (S.left 0 1 1)
  have hT : T ∈ S.rows M := S.flow_image h t (S.left_mem (one_mem _) 0 1)
  refine ⟨S.entry T 0 1,S.entry_mem hT 0 1,fun k x => ?_⟩
  have hf := S.flow_apply h t (S.left 0 1 1) (S.put 1 k x)
  rw [S.left_put, ite_eq_left rfl, one_apply_eq_self, S.flow_put h, S.flow_put h] at hf
  change _ = T _ at hf
  rw [S.entry_put hT] at hf
  have h' := congrArg (adjoint (S.put 0 k)) hf
  simp only [map_sum, S.take_put, and_true, ite_true, Finset.sum_ite_eq, Finset.mem_univ] at h'
  exact h'

/-- Two copies in one row differ by an element of the commutant. -/
theorem exists_cocycle' (t : ℝ) :
    ∃ w ∈ M.commutant, ∀ i x, S.part h i 0 t x = w (S.part h i 1 t x) := by
  let T := (S.flow h t).conjStarAlgEquiv (S.right 0 1 1)
  have hT : T ∈ S.flip.rows M.commutant :=
    S.commutant_le (S.flow_image' h t (S.right_mem (one_mem _) 0 1))
  refine ⟨S.flip.entry T 0 1,S.flip.entry_mem hT 0 1,fun i x => ?_⟩
  have hf := S.flow_apply h t (S.right 0 1 1) (S.put i 1 x)
  rw [S.right_put, ite_eq_left rfl, one_apply_eq_self, S.flow_put h, S.flow_put h] at hf
  change _ = T (S.flip.put 1 i _) at hf
  rw [S.flip.entry_put hT] at hf
  have h' := congrArg (adjoint (S.flip.put 0 i)) hf
  change adjoint (S.flip.put 0 i) (S.flip.put 0 i _) = _ at h'
  simp only [map_sum, S.flip.take_put, and_true, ite_true, Finset.sum_ite_eq, Finset.mem_univ] at h'
  exact h'

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
