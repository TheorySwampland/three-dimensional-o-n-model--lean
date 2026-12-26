module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Aperture

/-! The coefficient in the cylinder law is the stiffness measured in an ordered bulk phase at the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bulk

open MeasureTheory Stiffness
open scoped InnerProductSpace

variable {N : ℕ+} {β ρ A : ℝ}

theorem unit_response (h : ResponseLaw N β ρ A) (hm : 0 < spontaneousMagnetization N β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsErgodicGibbsState β ν)
    {e u : Spin N} (he : magnetization ν = spontaneousMagnetization N β • e.val)
    (hu : ⟪e.val,u.val⟫_ℝ = 0) :
    HasResponse β ν (planeRotation e u) (planeRotation e u) ρ := by
  obtain ⟨f,hf,hs,_⟩ := h.phase ν hν
  have hfe : f = e := Subtype.ext (smul_right_injective _ hm.ne' (hf.symm.trans he))
  subst f
  have hu' : ⟪u.val,e.val⟫_ℝ = 0 := (real_inner_comm _ _).trans hu
  have ha : planeRotation e u e.val = u.val := by
    simp only [planeRotation, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul,
      hu', zero_smul, sub_zero]
  have hr := hs _ _ (planeRotation_skew e u) (planeRotation_skew e u)
  simpa only [ha,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] using hr

theorem measured (hN : 2 ≤ N.val) (h : ResponseLaw N β ρ A)
    (hm : 0 < spontaneousMagnetization N β) : IsBulkStiffness N β ρ := by
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  obtain ⟨ν,hν,he⟩ := h.realized e
  obtain ⟨v,hv,hu⟩ := Markov.exists_unit_orthogonal hN e
  let u : Spin N := ⟨v,by simpa [Metric.mem_sphere] using hv⟩
  have ho : ⟪e.val,u.val⟫_ℝ = 0 := (real_inner_comm _ _).trans hu
  exact ⟨h.onset.mpr hm,ν,e,u,hν,he,ho,unit_response h hm hν he ho⟩

theorem exists_measured (N : ℕ+) (hN : 2 ≤ N.val) (β : ℝ) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) :
    ∃ ρ A : ℝ, IsBulkStiffness N β ρ ∧ ResponseLaw N β ρ A := by
  obtain ⟨ρ,A,_,_,h⟩ := stiffness_law N hN
  exact ⟨ρ β,A β,measured hN (h β hβ) hm,h β hβ⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bulk
end
