module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact spectral windows for the positive weight on one quadrant.
Inversion preserves the window and is continuous there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix Set Metric
open scoped MatrixOrder Matrix.Norms.L2Operator

def box (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) : Set (Matrix I I ℝ) :=
  Icc (Real.exp (-L) • (1 : Matrix I I ℝ)) (Real.exp L • (1 : Matrix I I ℝ))

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℝ} {h : Matrix I I ℝ}

omit [Fintype I] in
private theorem scalar_le {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix I I ℝ) ≤ b • (1 : Matrix I I ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

theorem one_mem (I : Type) [Fintype I] [DecidableEq I] (hL : 0 ≤ L) :
    (1 : Matrix I I ℝ) ∈ box I L :=
  ⟨by simpa only [one_smul] using
      (scalar_le (I := I) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))),
    by simpa only [one_smul] using
      (scalar_le (I := I) (Real.one_le_exp_iff.mpr hL))⟩

theorem positive (hh : h ∈ box I L) : h.PosDef := by
  have hlo : (h-Real.exp (-L) • (1 : Matrix I I ℝ)).PosSemidef := Matrix.le_iff.mp hh.1
  simpa only [sub_add_cancel] using
    PosDef.posSemidef_add hlo (PosDef.one.smul (Real.exp_pos (-L)))

omit [Fintype I] in
private theorem scalar_diagonal (a : ℝ) :
    a • (1 : Matrix I I ℝ) = diagonal (fun _ : I => a) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem map_scalar_diagonal (e : Matrix I I ℝ ≃⋆ₐ[ℝ] Matrix I I ℝ) (a : ℝ) :
    e (a • 1) = diagonal (fun _ : I => a) := by
  rw [map_smul,map_one,scalar_diagonal]

omit [Fintype I] in
private theorem diagonal_order {v w : I → ℝ} :
    diagonal v ≤ diagonal w ↔ ∀ i, v i ≤ w i := by
  rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  exact ⟨fun h i => sub_nonneg.mp (h i), fun h i => sub_nonneg.mpr (h i)⟩

private theorem diagonal_data (hh : h ∈ box I L) :
    ∃ e : Matrix I I ℝ ≃⋆ₐ[ℝ] Matrix I I ℝ, ∃ d : I → ℝ,
      (∀ x, ‖e x‖ = ‖x‖) ∧ e h = diagonal d ∧
        ∀ i, Real.exp (-L) ≤ d i ∧ d i ≤ Real.exp L := by
  have hH := (positive hh).isHermitian
  let e := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) (star hH.eigenvectorUnitary)
  let d := hH.eigenvalues
  have he : e h = diagonal d := by
    simpa only [e,d,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hs₁ := (map_le_map_iff e).mpr hh.1
  have hs₂ := (map_le_map_iff e).mpr hh.2
  rw [map_scalar_diagonal,he,diagonal_order] at hs₁
  rw [map_scalar_diagonal,he,diagonal_order] at hs₂
  refine ⟨e,d,fun x => ?_,he,fun i => ⟨hs₁ i,hs₂ i⟩⟩
  simp only [e,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem compact (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) : IsCompact (box I L) := by
  refine (isCompact_closedBall (0 : Matrix I I ℝ) (Real.exp L)).of_isClosed_subset isClosed_Icc ?_
  intro h hh
  obtain ⟨e,d,hn,hd,hl⟩ := diagonal_data hh
  rw [mem_closedBall,dist_zero_right,← hn h,hd,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).mpr fun i =>
    (Real.norm_of_nonneg ((Real.exp_pos (-L)).le.trans (hl i).1)).trans_le (hl i).2

theorem inverse (hh : h ∈ box I L) : h⁻¹ ∈ box I L := by
  obtain ⟨e,d,_,he,hl⟩ := diagonal_data hh
  have hp (i : I) : 0 < d i := (Real.exp_pos (-L)).trans_le (hl i).1
  have hinv : e h⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    have hu := (positive hh).isUnit.map_ringInverse e
    rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse, he] at hu
    rw [hu]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hp i).ne')
  constructor
  · apply (map_le_map_iff e).mp
    rw [hinv,map_scalar_diagonal,diagonal_order]
    intro i
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos L) (hp i)).mpr (hl i).2
  · apply (map_le_map_iff e).mp
    rw [hinv,map_scalar_diagonal,diagonal_order]
    intro i
    rw [show Real.exp L = (Real.exp (-L))⁻¹ by rw [Real.exp_neg,inv_inv]]
    exact (inv_le_inv₀ (hp i) (Real.exp_pos (-L))).mpr (hl i).1

theorem continuousOn_inv (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) :
    ContinuousOn (fun h => h⁻¹) (box I L) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  intro h hh
  have hu := (positive hh).isUnit
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at hc
  exact hc.continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
