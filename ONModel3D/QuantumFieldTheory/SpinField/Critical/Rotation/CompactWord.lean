module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TensorContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Compactly supported words span a dense subspace of the common
reflection space, even with the support constraint on each test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set Reconstruction
open scoped Topology InnerProductSpace ComplexConjugate

variable {N : ℕ+} {M : MomentFamily N} {R : Reconstruction.Mirror}
  {P : Region} {k : ℕ}

abbrev SideTest (P : Region) (k : ℕ) :=
  {f : Test 2 k // tsupport ⇑f ⊆ P k}

abbrev CompactWord (N : ℕ+) (P : Region) :=
  {u : HalfWord N P // HasCompactSupport ⇑u.test}

theorem dense_side_compact (P : Region) (k : ℕ) :
    Dense {f : SideTest P k | HasCompactSupport ⇑f.val} := by
  intro f
  rw [closure_subtype]
  let b : ContDiffBump (0 : Config 2 k) := ⟨1,2,one_pos,one_lt_two⟩
  apply mem_closure_of_tendsto ((SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff
    b.hasCompactSupport b.eventuallyEq_one f.val).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hb : HasCompactSupport (fun x => b (ε • x)) := b.hasCompactSupport.comp_smul hε
  have he := SchwartzMap.smulLeftCLM_apply
    (hb.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul ε))) f.val
  refine ⟨⟨_,?_⟩,?_,rfl⟩
  · rw [he]
    exact (tsupport_smul_subset_right _ _).trans f.property
  · change HasCompactSupport ⇑(SchwartzMap.smulLeftCLM ℂ (fun x => b (ε • x)) f.val)
    rw [he]
    exact hb.smul_right

theorem reflect_compact (R : Reconstruction.Mirror) {f : Test 2 k}
    (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(reflect R f) := by
  let T := (ContinuousLinearEquiv.piCongrRight (fun _ : Fin k => R)).toHomeomorph
  have he : ⇑(reflect R f) = conj ∘ ⇑f ∘ T := funext (reflect_apply R f)
  rw [he]
  exact (hf.comp_homeomorph T).comp_left (map_zero _)

variable (h : ReflectedSpace M R P)

def sideVector (l : Fin k → Fin N) (f : SideTest P k) : h.gram.Space :=
  h.gram.vector ⟨k,l,f.val,f.property⟩

def compactVector (u : CompactWord N P) : h.gram.Space := h.gram.vector u.val

theorem continuous_sideVector (l : Fin k → Fin N) :
    Continuous (sideVector h l) := by
  let V := sideVector h l
  have he (f g : SideTest P k) : ⟪V f,V g⟫_ℂ =
      M (k+k) (Fin.append l l) (reflectedTensor R f.val g.val) :=
    h.gram.inner_vector _ _
  have hc : Continuous (fun q : SideTest P k × SideTest P k => (⟪V q.1,V q.2⟫_ℂ).re) := by
    simp_rw [he]
    exact Complex.continuous_re.comp ((M _ _).continuous.comp
      ((continuous_reflectedTensor R).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))))
  rw [continuous_iff_continuousAt]
  intro g
  have hsq : Continuous (fun f => ‖V f - V g‖^2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((hc.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))).add continuous_const
  have hs : Continuous (fun f => ‖V f - V g‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hs.tendsto' g 0 (by simp)

theorem dense_compact_words :
    DenseRange (Finsupp.linearCombination ℂ (compactVector h)) := by
  rw [DenseRange,← LinearMap.coe_range,Finsupp.range_linearCombination]
  apply Dense.of_closure
  rw [← Submodule.topologicalClosure_coe]
  apply h.gram.dense_domain.mono
  change h.gram.domain ≤ _
  rw [← h.gram.span_vector]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  let f : SideTest P u.order := ⟨u.test,u.support⟩
  have hv := image_closure_subset_closure_image (continuous_sideVector h u.labels)
    (mem_image_of_mem _ (dense_side_compact P u.order f))
  rw [Submodule.topologicalClosure_coe]
  apply closure_mono _ hv
  rintro _ ⟨g,hg,rfl⟩
  exact Submodule.subset_span ⟨⟨⟨u.order,u.labels,g.val,g.property⟩,hg⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
