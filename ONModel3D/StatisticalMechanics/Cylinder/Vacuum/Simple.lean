module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Value

/-! A nonzero wave at the vacuum value never vanishes. Cancelling any
one evaluation of two such waves proves simplicity over the complex numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

variable {f g : Wave N L}

theorem nonzero (h : IsVacuumValue N L β r) (he : IsEigenfunction β r f)
    (hf : f ≠ 0) (s : Layer N L) : f s ≠ 0 := by
  refine nonvanishing ?_ (eigen_iff.mp he) hf s
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]
  exact (lead_eq h).symm

theorem proportional (h : IsVacuumValue N L β r) (hf : f ≠ 0)
    (he : IsEigenfunction β r f) (hg : IsEigenfunction β r g) :
    ∃ c : ℂ, g = c • f := by
  obtain ⟨s⟩ := nonempty N L
  let c := g s / f s
  refine ⟨c,sub_eq_zero.mp ?_⟩
  have ht : IsEigenfunction β r (g - c • f) := by
    rw [← mem_eigenspace]
    exact Submodule.sub_mem _ (mem_eigenspace.mpr hg)
      (Submodule.smul_mem _ c (mem_eigenspace.mpr he))
  by_contra hn
  apply nonzero h ht hn s
  unfold c
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (nonzero h he hf s), sub_self]

theorem eigenspace_eq (h : IsVacuumValue N L β r) (hf : f ≠ 0)
    (he : IsEigenfunction β r f) :
    Module.End.eigenspace (B N L β) (r : ℂ) = Submodule.span ℂ {f} := by
  refine le_antisymm (fun g hg => ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace.mpr he)))
  obtain ⟨c,rfl⟩ := proportional h hf he (mem_eigenspace.mp hg)
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))

theorem simple (h : IsVacuumValue N L β r) :
    Module.finrank ℂ (Module.End.eigenspace (B N L β) (r : ℂ)) = 1 := by
  obtain ⟨f,hf,he⟩ := h.2.1
  rw [eigenspace_eq h hf he, finrank_span_singleton hf]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
