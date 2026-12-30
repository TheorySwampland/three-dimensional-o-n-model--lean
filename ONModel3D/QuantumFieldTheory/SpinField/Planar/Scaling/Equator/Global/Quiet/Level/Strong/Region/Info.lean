module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Gain
public import UniqueCFT.Entropy.Pinned.Profile
public import UniqueCFT.Entropy.WordFinite
public import UniqueCFT.Entropy.SSA.Definition
import Mathlib.Analysis.Matrix.Spectrum

/-! A real density matrix supplies an ordered family of spectral
projections in the complex spin factor. Summing homogeneous information
over the outcomes of a measurement yields the pinned information. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region

open Equator.Loop.Time.Light
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {α : Type*} [DecidableEq α] {s t U : Finset α}

private theorem real_diagonal {β : Type*} [Fintype β] [DecidableEq β]
    {A : Matrix β β ℝ} (hA : A.IsHermitian) :
    ∃ V : unitary (Matrix β β ℂ), star V.val * A.map Complex.ofReal * V.val =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  let f : ℝ →+* ℂ := Complex.ofRealHom
  let U := hA.eigenvectorUnitary
  have hs (X : Matrix β β ℝ) : star (X.map f) = (star X).map f := by
    ext i j
    simp [Matrix.star_apply,f]
  have ho : (1 : Matrix β β ℝ).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  have hv : U.val.map f ∈ unitary (Matrix β β ℂ) := by
    constructor
    · rw [hs,← Matrix.map_mul,U.property.1,ho]
    rw [hs,← Matrix.map_mul,U.property.2,ho]
  refine ⟨⟨U.val.map f,hv⟩,?_⟩
  change star (U.val.map f) * A.map f * U.val.map f = _
  have h := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [hs,← Matrix.map_mul,← Matrix.map_mul,h]
  ext i j
  by_cases he : i = j <;> simp [he,f]

variable {v : LatticeSpace U} {A : Matrix (Pattern s) (Pattern s) ℝ} {hs : s ⊆ U}

theorem spectrum_of_real (hA : A.IsHermitian)
    (hv : ∀ X, expect v (Wave.onRegion hs X) = (A.map Complex.ofReal * X).trace) :
    ∃ S : Spectrum (Region hs) (Fin (Fintype.card (Pattern s))),
      S.Diagonal v ∧ ∀ i, S.weights v i = hA.eigenvalues₀ i := by
  obtain ⟨V,hV⟩ := real_diagonal hA
  let e : Fin (Fintype.card (Pattern s)) ≃ Pattern s :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let c : Chart (Region hs) (Fintype.card (Pattern s)) :=
    ((Matrix.reindexStarAlgEquiv ℂ ℂ e).trans (Unitary.conjStarAlgAut ℂ _ V)).trans
      (matrixEquiv hs)
  have hx (x : Matrix (Fin (Fintype.card (Pattern s))) (Fin (Fintype.card (Pattern s))) ℂ) :
      expect v (c.rep x) = ∑ i, (hA.eigenvalues₀ i : ℂ) * x i i := by
    change expect v (matrixEquiv hs
      (Unitary.conjStarAlgAut ℂ _ V (Matrix.reindex e e x))).val = _
    rw [matrixEquiv_apply,hv,Unitary.conjStarAlgAut_apply,← mul_assoc,
      Matrix.trace_mul_cycle,← mul_assoc,hV]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (hA.eigenvalues₀ i : ℂ) * x i i)
  have hw (i) : c.spectrum.weights v i = hA.eigenvalues₀ i := by
    apply Complex.ofReal_injective
    rw [Spectrum.weights,← Ray.expect_eq]
    change expect v (c.rep (Matrix.single i i 1)) = _
    rw [hx]
    simp [Matrix.single_apply]
  refine ⟨c.spectrum,?_,hw⟩
  intro a ha
  obtain ⟨x,he⟩ := c.surjective ⟨a,ha⟩
  have h' : c.rep x = a := congrArg (fun y : (Region hs).toStarSubalgebra => y.val) he
  rw [← h',hx,Spectrum.mix_apply]
  simp only [hw,c.coeff]

theorem entropy_of_real (hA : A.IsHermitian)
    (hv : ∀ X, expect v (Wave.onRegion hs X) = (A.map Complex.ofReal * X).trace) :
    factorEntropy v (Region hs) = UniqueCFT.Entropy.entropy A := by
  obtain ⟨S,hd,hw⟩ := spectrum_of_real hA hv
  rw [hd.factor_eq,Spectrum.entropy,entropy_eq hA]
  simp only [hw]
  let e : Fin (Fintype.card (Pattern s)) ≃ Pattern s :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  exact congrArg Neg.neg (e.symm.sum_comp fun i =>
    hA.eigenvalues₀ i * Real.log (hA.eigenvalues₀ i)).symm

open MeasureTheory Read.Mix

variable (μ : ProbabilityMeasure (α → Bool))

theorem full_entropy (hs : s ⊆ U) :
    factorEntropy (Wave.full μ U) (Region hs) = finiteEntropy μ U s :=
  entropy_of_real (reduction_posSemidef _ _ _).isHermitian (expect_full μ hs)

theorem full_info (hs : s ⊆ U) (ht : t ⊆ U) (hd : Disjoint s t) :
    mutualInfo (Wave.full μ U) (Region hs) (Region ht) =
      Partition.info (Pinned.profile μ U) ∅ s t := by
  rw [mutual_eq_entropy (Wave.norm_full μ U) (factor _) (factor _) (apart hd),
    disjoint_join hd,full_entropy,full_entropy,full_entropy,Pinned.info_unpinned μ hs ht,
    cmi,Finset.union_empty,Finset.empty_union,finiteEntropy_empty,sub_zero]

theorem spectrum_project (hs : s ⊆ U) (ht : t ⊆ U) (hd : Disjoint s t) (z : Pattern t) :
    let v := recordProjection ht z (Wave.full μ U)
    ∃ S : Spectrum (Region hs) (Fin (Fintype.card (Pattern s))), ∀ i,
      S.weights v i = ‖v‖^2 *
        (reduction_posSemidef (PinnedLaw μ z) s ((U \ t) \ s)).isHermitian.eigenvalues₀ i := by
  obtain ⟨S,_,hw⟩ := spectrum_of_real
    (reduction_posSemidef (PinnedLaw μ z) s ((U \ t) \ s)).isHermitian
    (branch_expect μ ht z (Finset.subset_sdiff.mpr ⟨hs,hd⟩))
  refine ⟨S,fun i => ?_⟩
  rw [norm_sq_project_full,project_full,← hw,Spectrum.weights,Spectrum.weights,
    Ray.weight,Ray.weight,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Real.sq_sqrt (weight_nonneg μ z)]

variable {Z : Finset α}

theorem branch_entropy (hZ : Z ⊆ U) (z : Pattern Z) (hs : s ⊆ U \ Z) :
    factorEntropy (branch μ hZ z) (Region (hs.trans Finset.sdiff_subset)) =
      finiteEntropy (PinnedLaw μ z) (U \ Z) s :=
  entropy_of_real (reduction_posSemidef _ _ _).isHermitian (branch_expect μ hZ z hs)

theorem branch_mutual (hZ : Z ⊆ U) (z : Pattern Z)
    (hs : s ⊆ U \ Z) (ht : t ⊆ U \ Z) (hd : Disjoint s t) :
    mutualInfo (branch μ hZ z) (Region (hs.trans Finset.sdiff_subset))
      (Region (ht.trans Finset.sdiff_subset)) =
        cmi (finiteEntropy (PinnedLaw μ z) (U \ Z)) s ∅ t := by
  rw [mutual_eq_entropy (norm_branch μ hZ z) (factor _) (factor _) (apart hd),
    disjoint_join hd,branch_entropy μ hZ z hs,branch_entropy μ hZ z ht,
    branch_entropy μ hZ z (Finset.union_subset hs ht),cmi,
    Finset.union_empty,Finset.empty_union,finiteEntropy_empty,sub_zero]

theorem projected_info (hZ : Z ⊆ U) (hs : s ⊆ U \ Z) (ht : t ⊆ U \ Z) (hd : Disjoint s t) :
    (∑ z : Pattern Z, value (Region (hs.trans Finset.sdiff_subset))
      (Region (ht.trans Finset.sdiff_subset)) (recordProjection hZ z (Wave.full μ U))) =
        Partition.info (Pinned.profile μ U) Z s t := by
  rw [Pinned.info_eq_average μ hs ht]
  apply Finset.sum_congr rfl
  intro z _
  rw [project_full]
  by_cases hz : weight μ z = 0
  · rw [hz,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,value_zero,zero_mul]
  have hp := Real.sqrt_pos.mpr ((weight_nonneg μ z).lt_of_ne (Ne.symm hz))
  rw [value_smul _ _ hp,Real.sq_sqrt (weight_nonneg μ z),
    value_unit (norm_branch μ hZ z),branch_mutual μ hZ z hs ht hd]

theorem projected_gain {X W : Finset α} (hZ : Z ⊆ U) (hs : s ⊆ U \ Z)
    (hX : X ⊆ U \ Z) (hW : W ⊆ U \ Z) (hd : Disjoint s W) (hXW : X ⊆ W) :
    (∑ z : Pattern Z, gain (Region (hs.trans Finset.sdiff_subset))
      (Region (hX.trans Finset.sdiff_subset)) (Region (hW.trans Finset.sdiff_subset))
      (recordProjection hZ z (Wave.full μ U))) =
        Partition.info (Pinned.profile μ U) Z s W - Partition.info (Pinned.profile μ U) Z s X := by
  simp only [gain,Finset.sum_sub_distrib]
  rw [projected_info μ hZ hs hW hd,projected_info μ hZ hs hX (hd.mono_right hXW)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Region
end
