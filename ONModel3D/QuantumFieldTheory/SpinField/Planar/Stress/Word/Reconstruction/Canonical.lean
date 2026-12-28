module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Cauchy

/-! Construction of all mixed reference limits without a prescribed continuum stress kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ}
  {l : Fin n → Fin 2 ⊕ Tensor} {a : ℕ → Spacing}

/-- Permutation invariance of the chosen representative already holds
before its defining sequences have been shown to converge. -/
theorem canonical_permutation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (n : ℕ) (u : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (π : Equiv.Perm (Fin n)) :
    referenceKernel ν Δ B z D n (u ∘ π) (y ∘ π) = referenceKernel ν Δ B z D n u y := by
  unfold referenceKernel
  exact congrArg (limUnder atTop)
    (funext fun k => reference_permute ν Δ B z D (integerMesh k) k u (meshSite k ∘ y) π)

theorem canonical_magnetization (hK : ∀ n, HasSpinKernelLimit ν z K n)
    (Δ B : ℝ) (D : Calibration) (n : ℕ) (u : Fin n → Fin 2) (y : Config 2 n)
    (hi : Function.Injective y) :
    referenceKernel ν Δ B z D n (.inl ∘ u) y = K n u y := by
  have ht := hK n u y hi integerMesh integerMesh_vanishing _ (tendsto_meshConfig y)
  unfold referenceKernel
  refine Tendsto.limUnder_eq ?_
  exact ht.congr fun k => (word_reference_spin ν Δ B z D _ _ _ _).symm

private theorem fixed_at_mesh (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (p : Point 2) (q : Config 2 n) (A : Tensor) (u : Fin n → Fin 2 ⊕ Tensor) :
    limUnder atTop (fixed ν Δ B z D integerMesh (Splitting.symmetricPart A) u
        (fun k => meshSite k p) (fun k => meshSite k ∘ q)) =
      referenceKernel ν Δ B z D (n+1) (Fin.cons (.inr A) u) (Fin.cons p q) := by
  rw [fixed_symmetric]
  unfold referenceKernel
  apply congrArg (limUnder atTop)
  funext k
  rw [fixed, Fin.comp_cons (meshSite k)]

/-- Once words with two added spins converge, a Cauchy argument both
constructs the new insertion and identifies its fixed-mesh value. -/
theorem canonical_split (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : Approximates ν Δ B z D)
    (ih : ∀ i : Fin 2, Reads ν Δ B z D (referenceKernel ν Δ B z D)
      (Fin.cons (.inl i) (Fin.cons (.inl i) l))) (A : Tensor)
    (p : Point 2) (q : Config 2 n) (hi : Function.Injective (Fin.cons p q)) :
    Tendsto (split (referenceKernel ν Δ B z D) Δ B (Splitting.symmetricPart A) p l q)
      (𝓝[>] 0) (𝓝 (referenceKernel ν Δ B z D (n+1) (Fin.cons (.inr A) l) (Fin.cons p q))) := by
  have hr := rows hν hS h hD ih integerMesh_vanishing (tendsto_meshSite p)
    (tendsto_meshConfig q) hi (Splitting.symmetricPart A)
  have hs := hc integerMesh_vanishing (tendsto_meshSite p) (tendsto_meshConfig q)
    hi _ (Splitting.symmetricPart_symm A) l
  obtain ⟨v, hg, hu⟩ := hr.exists_limit integerMesh_vanishing hs
  rw [← fixed_at_mesh, hu.limUnder_eq]
  exact hg

/-- Every mixed reference word converges to the canonical kernel. No
point-split limit or candidate tensor has been supplied. -/
theorem canonical_reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : Approximates ν Δ B z D) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Reads ν Δ B z D (referenceKernel ν Δ B z D) l := by
  have hK := spinKernelLimit_of_conformal hν hS h
  exact Splitting.induction (fun _ u => Reads ν Δ B z D (referenceKernel ν Δ B z D) u)
    (Reads.spin hK (canonical_magnetization hK Δ B D))
    (fun _ _ π => Reads.permute (fun m l y _ => canonical_permutation ν Δ B z D m l y) π)
    (fun _ _ A ih => Reads.tensor hν hS h hD hc ih A (canonical_split hν hS h hD hc ih A))

theorem canonical_pointSplitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (hc : Approximates ν Δ B z D) :
    HasPointSplitting (referenceKernel ν Δ B z D) Δ B := by
  intro m u q p hi A hA
  have ih := canonical_reads hν hS h hD hc
  have hl := canonical_split hν hS h hD hc (l := u) (fun _ => ih _ _) A p q hi
  rw [symmetricPart_of_symm hA] at hl
  have ht : Tendsto (fun r : ℝ => (Real.sqrt 2)⁻¹ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero, id_eq] using TendstoNhdsWithinIoi.const_mul
      (by positivity : 0 < (Real.sqrt 2)⁻¹)
      (show Tendsto id (𝓝[>] 0) (𝓝[>] (0 : ℝ)) from tendsto_id)
  apply (hl.comp ht).congr
  intro r
  rw [Function.comp_apply, split, mul_inv_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0)]

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
