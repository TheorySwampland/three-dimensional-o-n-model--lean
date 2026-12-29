module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Test
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Invert the stationary marker once in the quotient. Every scalar reading
uses that same inverse, including the two ordinary residues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue read residue_read read_surjective)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem Cotangent.Record.coframe (r : Cotangent.Record T F hz M) :
    ∃ R : Table ι (QuotientRing ι F M), ∀ i j,
      (∑ t, r.mark i t * R t j) = if i = j then 1 else 0 := by
  let P : Matrix ι ι (QuotientRing ι F M) := Matrix.of r.mark
  let φ := (residue F M hz).toRingHom
  have he : φ.mapMatrix P = 1 := by
    funext i j
    rw [Matrix.one_apply]
    exact r.initial i j
  have hh : φ P.det = 1 := by rw [RingHom.map_det,he,Matrix.det_one]
  have hu : IsUnit P.det := by
    obtain ⟨y,hy⟩ := read_surjective F M P.det
    have hc : constantCoeff y = 1 := by
      rw [← residue_read F M hz,hy]
      exact hh
    have hu : IsUnit y := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
    rw [← hy]
    exact hu.map (read F M)
  refine ⟨fun i j => P⁻¹ i j,fun i j => ?_⟩
  simpa only [Matrix.mul_apply,Matrix.one_apply] using!
    congrFun (congrFun (Matrix.mul_nonsing_inv P hu) i) j

omit [DecidableEq ι] in
private theorem matrix_pull {R : Type} [CommRing R] (K B : Table ι R) :
    Matrix.of (pull K B) = Matrix.of K * Matrix.of B * (Matrix.of K).transpose := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,pull,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem pull_cancel {R : Type} [CommRing R] {K Q : Table ι R} (B : Table ι R)
    (hr : ∀ i j, (∑ t, K i t * Q t j) = if i = j then 1 else 0) :
    pull K (pull Q B) = B := by
  have hq : Matrix.of K * Matrix.of Q = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hr i j
  have h : Matrix.of (pull K (pull Q B)) = Matrix.of B := by
    rw [matrix_pull,matrix_pull,← Matrix.mul_assoc,← Matrix.mul_assoc,hq,
      Matrix.one_mul,Matrix.mul_assoc,← Matrix.transpose_mul,hq,Matrix.transpose_one,Matrix.mul_one]
  exact congrArg (fun D : Matrix ι ι R => fun i j => D i j) h

theorem residue_cancel {K Q : Table ι (QuotientRing ι F M)} (B : Table ι (QuotientRing ι F M))
    (hk : ∀ i j, residue F M hz (K i j) = if i = j then 1 else 0)
    (hq : ∀ i j, (∑ t, K i t * Q t j) = if i = j then 1 else 0) (i j : ι) :
    residue F M hz (pull Q B i j) = residue F M hz (B i j) := by
  have h := pull_map (residue F M hz) K (pull Q B) i j
  rw [pull_cancel B hq,pull_base _ hk] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
