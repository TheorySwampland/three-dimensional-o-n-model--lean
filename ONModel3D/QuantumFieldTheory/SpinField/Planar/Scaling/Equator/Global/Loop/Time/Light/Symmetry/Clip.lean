module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Projection.Support
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-! Truncating a bounded operator while preserving its action on a reducing subspace. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem projection_mul_posPart_eq_zero {e T : H →L[ℂ] H} (he : IsStarProjection e)
    (hT : IsSelfAdjoint T) (hc : Commute e T) (hn : e * T * e ≤ 0) : e * T⁺ = 0 := by
  have hmul {F : H →L[ℂ] H} (hF : Commute e F) : e * F * e = e * F := by
    rw [mul_assoc, ← hF.eq, ← mul_assoc, he.isIdempotentElem.eq]
  have hcp : Commute e T⁺ := (hc.symm.cfcₙ_real (·⁺)).symm
  have hcn : Commute e T⁻ := (hc.symm.cfcₙ_real (·⁻)).symm
  have hp : 0 ≤ e * T⁺ := by
    simpa only [he.isSelfAdjoint.star_eq, hmul hcp] using
      star_left_conjugate_nonneg (CFC.posPart_nonneg T) e
  have hneg : 0 ≤ e * T⁻ := by
    simpa only [he.isSelfAdjoint.star_eq, hmul hcn] using
      star_left_conjugate_nonneg (CFC.negPart_nonneg T) e
  have hd : e * T = e * T⁺ - e * T⁻ := by rw [← mul_sub, CFC.posPart_sub_negPart T hT]
  have hz : (e * T⁺) * (e * T⁻) = 0 := by
    rw [← mul_assoc, hmul hcp, mul_assoc, CFC.posPart_mul_negPart, mul_zero]
  have hs : IsSelfAdjoint (e * T) := by
    rw [IsSelfAdjoint, star_mul, he.isSelfAdjoint.star_eq, hT.star_eq, hc.eq]
  exact (CFC.posPart_negPart_unique hd hz hp hneg).1.symm.trans
    ((CFC.posPart_eq_zero_iff _ hs).mpr (hmul hc ▸ hn))

/-- An operator can be clipped at a given norm bound inside its von Neumann algebra
while preserving its action on a reducing subspace where the bound already holds. -/
theorem clip (A : VonNeumannAlgebra H) (B e : H →L[ℂ] H) (hB : B ∈ A)
    (he : e ∈ A.commutant) (hp : IsStarProjection e) {K : ℝ} (hK : 0 < K)
    (hn : ‖B * e‖ ≤ K) : ∃ C ∈ A, ‖C‖ ≤ K ∧ C * e = B * e := by
  let F := star B * B
  let k := K ^ 2
  let T := F - k • (1 : H →L[ℂ] H)
  have hk : 0 ≤ k := sq_nonneg K
  have hF : F ∈ A := mul_mem (star_mem hB) hB
  have hscalar : k • (1 : H →L[ℂ] H) ∈ A := by
    change (k : ℂ) • (1 : H →L[ℂ] H) ∈ A
    exact A.toStarSubalgebra.smul_mem (one_mem A) _
  have hTmem : T ∈ A := sub_mem hF hscalar
  have hTs : IsSelfAdjoint T := by
    change star (star B * B - k • (1 : H →L[ℂ] H)) =
      star B * B - k • (1 : H →L[ℂ] H)
    simp only [star_sub, star_mul, star_star, star_smul, star_trivial, star_one]
  have hc : Commute e T := (VonNeumannAlgebra.mem_commutant_iff.mp he T hTmem).symm
  have hcorner : star (B * e) * (B * e) ≤ k • (1 : H →L[ℂ] H) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hk (star_mul_self_nonneg _)).mp ?_
    rw [CStarRing.norm_star_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcompress : e * T * e ≤ 0 := by
    have h := star_left_conjugate_le_conjugate hcorner e
    have hlhs : star e * (star (B * e) * (B * e)) * e = e * F * e := by
      simp only [F, star_mul, hp.isSelfAdjoint.star_eq]
      calc
        _ = (e * e) * (star B * B) * (e * e) := by noncomm_ring
        _ = _ := by rw [hp.isIdempotentElem.eq]
    rw [hlhs, hp.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc,
      mul_one, hp.isIdempotentElem.eq] at h
    simpa only [T, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one,
      hp.isIdempotentElem.eq] using sub_nonpos.mpr h
  have hepos : e * T⁺ = 0 := projection_mul_posPart_eq_zero hp hTs hc hcompress
  have hTpos : T⁺ ∈ A := by
    rw [← VonNeumannAlgebra.commutant_commutant A, VonNeumannAlgebra.mem_commutant_iff]
    intro Y hY
    have hy : Commute T Y := VonNeumannAlgebra.mem_commutant_iff.mp hY T hTmem
    simpa only [← CFC.posPart_def] using (hy.cfcₙ_real (·⁺)).eq.symm
  let P := T⁺.range.topologicalClosure.starProjection
  let Q : H →L[ℂ] H := 1 - P
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hQ : IsStarProjection Q := hP.one_sub
  have hQmem : Q ∈ A := sub_mem (one_mem A) (range_projection_mem A hTpos)
  have hPe : P * e = 0 := by
    have h : e * P = 0 := mul_range_projection_zero hepos
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, star_zero] using
      congrArg star h
  have hPa : P * T⁺ = T⁺ := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (subset_closure ⟨x, rfl⟩)
  have hQa : Q * T⁺ = 0 := by simp [Q, sub_mul, hPa]
  have hQt : Q * T * Q ≤ 0 := by
    calc
      _ = Q * (T⁺ - T⁻) * Q := by rw [CFC.posPart_sub_negPart T hTs]
      _ = -(Q * T⁻ * Q) := by simp only [mul_sub, hQa, zero_sub, neg_mul]
      _ ≤ 0 := neg_nonpos.mpr (by
        simpa only [hQ.isSelfAdjoint.star_eq] using
          star_left_conjugate_nonneg (CFC.negPart_nonneg T) Q)
  let C := B * Q
  refine ⟨C, mul_mem hB hQmem, ?_, ?_⟩
  · have hGram : star C * C ≤ k • (1 : H →L[ℂ] H) := calc
      _ = Q * F * Q := by simp only [C, F, star_mul, hQ.isSelfAdjoint.star_eq, mul_assoc]
      _ ≤ k • Q := sub_nonpos.mp (by
        simpa only [T, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
          hQ.isIdempotentElem.eq] using hQt)
      _ ≤ _ := smul_le_smul_of_nonneg_left (sub_le_self _ hP.nonneg) hk
    have hnorm := (CStarAlgebra.norm_le_iff_le_algebraMap _ hk (star_mul_self_nonneg C)).mpr
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hGram)
    rw [CStarRing.norm_star_mul_self, ← pow_two] at hnorm
    exact (sq_le_sq₀ (norm_nonneg _) hK.le).mp hnorm
  · simp [C, Q, mul_assoc, sub_mul, hPe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
