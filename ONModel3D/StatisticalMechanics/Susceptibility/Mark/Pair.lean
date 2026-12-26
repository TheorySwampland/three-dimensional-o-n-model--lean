module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Ward

/-! The same-sign pair and its version with an extra transverse pair.
Rotating only the first pair leaves the two additional readings unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (Positive positive_X positive_one)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem pair_nonneg (hf : 0 ≤ f) {p : Poly V N} (hp : Positive p) (ht : turn A.k A.i p = 0)
    (a b : V) : 0 ≤ read A f (pairing A.i A.k a b * p) := by
  rw [read, ward_pair A.ik.symm (free_k A f) (along_i A f) ht]
  exact read_nonneg A hf ((((positive_X _).mul (positive_X _)).mul hp).mul (positive_leg _ hf))

theorem tagged_nonneg (hf : 0 ≤ f) (a b x y : V) :
    0 ≤ read A f (pairing A.i A.k a b * (X (x,A.j) * X (y,A.j))) := by
  refine pair_nonneg A hf ((positive_X _).mul (positive_X _)) ?_ _ _
  simp [turn, Derivation.leibniz, rot_X_other A.ij.symm A.jk]

theorem pair_le (f : V → ℝ) (a b : V) :
    read A f (pairing A.i A.k a b) ≤ A.m f a * A.m f b := by
  rw [pairing, map_sub, free_pairing]
  have h := Probe.defect_nonneg A f a b
  rw [Frame.defect] at h
  have he : read A f (X (a,A.i) * X (b,A.i)) =
      mean (A.action f) (fun σ => (σ a).val A.i * (σ b).val A.i) := by
    rw [read_apply]
    exact congrArg _ (funext fun σ => by simp)
  rw [he]
  linarith only [h]

/-- The weight when the two marks use the same copy of an edge. -/
theorem pair (hf : 0 ≤ f) (a b : V) :
    mean (A.action f) (fun σ => (σ a).val A.i * (σ b).val A.i - (σ a).val A.k * (σ b).val A.k) ∈
      Set.Icc 0 (A.m f a * A.m f b) := by
  have h := pair_nonneg A hf positive_one (Derivation.map_one_eq_zero _) a b
  rw [mul_one] at h
  have he : read A f (pairing A.i A.k a b) = mean (A.action f)
      (fun σ => (σ a).val A.i * (σ b).val A.i - (σ a).val A.k * (σ b).val A.k) := by
    rw [read_apply]
    exact congrArg _ (funext fun σ => by simp [pairing])
  rw [← he]
  exact ⟨h, pair_le A f a b⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
