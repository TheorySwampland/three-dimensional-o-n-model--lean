module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space
public import UniqueCFT.Entropy.StatePin

/-! A decomposition into two visible regions and their complement is
only a permutation of the entries of the full square-root vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix MeasureTheory UniqueCFT.Entropy

variable {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {s t U : Finset α}

def full (U : Finset α) : EuclideanSpace ℂ (Pattern U) :=
  WithLp.toLp 2 fun x => (Real.sqrt (weight μ x) : ℂ)

theorem norm_full (U : Finset α) : ‖full μ U‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simpa only [full, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (weight_nonneg μ _)] using sum_weight μ U

def array (U : Finset α) (hd : Disjoint s t) :
    Matrix (Pattern s × Pattern t) (Pattern (U \ (s ∪ t))) ℝ :=
  (amplitude μ (s ∪ t) (U \ (s ∪ t))).submatrix (split hd rfl).symm id

theorem joint_eq_array (U : Finset α) (hd : Disjoint s t) :
    Mutual.finiteJoint μ U hd = array μ U hd * (array μ U hd)ᵀ := by
  rw [Mutual.finiteJoint, Matrix.reindex_apply, reduction, conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).symm

def pattern (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    Pattern U ≃ (Pattern s × Pattern t) × Pattern (U \ (s ∪ t)) :=
  (split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hu)).trans
    ((split hd rfl).prodCongr (Equiv.refl _))

def permute (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    Space (Pattern s × Pattern t) (Pattern (U \ (s ∪ t))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Pattern U) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pattern hd hu).symm

theorem permute_array (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    permute hd hu (embed ((array μ U hd).map Complex.ofReal)) = full μ U := by
  ext p
  obtain ⟨⟨x,z⟩,rfl⟩ := (pattern hd hu).symm.surjective p
  change ((array μ U hd) ((pattern hd hu) ((pattern hd hu).symm (x,z))).1
    ((pattern hd hu) ((pattern hd hu).symm (x,z))).2 : ℂ) =
      (Real.sqrt (weight μ ((pattern hd hu).symm (x,z))) : ℂ)
  rw [Equiv.apply_symm_apply]
  simp only [weight, pattern, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, cylinder_split_symm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
