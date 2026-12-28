module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Two moving spacings can be compared through their common larger
spacing. The extra dilations approach one from above on both sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

private theorem common_upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : Vanishing b)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    {v w : ℕ → Spacing} (hv : ∀ j, 1 ≤ (v j).val) (hw : ∀ j, 1 ≤ (w j).val)
    (hv' : Tendsto (fun j => (v j).val) atTop (𝓝 1))
    (hw' : Tendsto (fun j => (w j).val) atTop (𝓝 1))
    (he : ∀ j, Dilation.mesh (w j) (b j) = Dilation.mesh (v j) (a j)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (b j)) atTop (𝓝 μ) ∧
      Tendsto (fun j => probeNorm ν S p (b j) / probeNorm ν S p (a j)) atTop (𝓝 1) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨hva, hra⟩ := above hν hS hp ha hl hv hv'
  have ht : Tendsto (fun j => law ν S (probeUnit ν S p) (b j)) atTop (𝓝 μ) := by
    refine tendsto_of_subseq_tendsto fun k hk => ?_
    have hb' : Vanishing (b ∘ k) := hb.comp hk
    obtain ⟨l, η, hl, hη, _⟩ := probe_extract hν hS hp hb'
    have hkl := hk.comp hl.tendsto_atTop
    have hwb := (above hν hS hp (hb'.subseq hl) hη.1 (u := w ∘ (k ∘ l))
      (fun j => hw _) (hw'.comp hkl)).1
    have heq : η = μ := by
      refine tendsto_nhds_unique_of_eventuallyEq hwb (hva.comp hkl) ?_
      exact Eventually.of_forall fun j => congrArg (law ν S (probeUnit ν S p)) (he _)
    exact ⟨l, heq ▸ hη.1⟩
  have hr := hra.div (above hν hS hp hb ht hw hw').2 one_ne_zero
  rw [div_one] at hr
  refine ⟨ht, hr.congr' ?_⟩
  have hu := mesh_vanishing ha hv'
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hu).eventually (probe_pos hν hS hp)]
    with j hj
  simp only [Pi.div_apply, he, div_div_div_cancel_left₀ _ _ hj.ne']

/-- The multiplier may vary on the original realizing sequence. Both the
normalized law and the ratio of the raw units converge on that sequence. -/
theorem moving_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (Dilation.mesh (u j) (a j))) atTop
      (𝓝 (act p r μ)) ∧
    Tendsto (fun j => probeNorm ν S p (Dilation.mesh (u j) (a j)) / probeNorm ν S p (a j))
      atTop (𝓝 (gain p r μ)) := by
  let m (j : ℕ) := max r.val (u j).val
  have hm (j : ℕ) : 0 < m j := r.property.trans_le (le_max_left _ _)
  let v (j : ℕ) : Spacing := ⟨m j / r.val, div_pos (hm j) r.property⟩
  let w (j : ℕ) : Spacing := ⟨m j / (u j).val, div_pos (hm j) (u j).property⟩
  have hv (j : ℕ) : 1 ≤ (v j).val := (one_le_div r.property).mpr (le_max_left _ _)
  have hw (j : ℕ) : 1 ≤ (w j).val := (one_le_div (u j).property).mpr (le_max_right _ _)
  have hr : Tendsto (fun j => (u j).val) atTop (𝓝 r.val) := tendsto_subtype_rng.mp hu
  have hmax : Tendsto m atTop (𝓝 r.val) := by
    simpa only [max_self] using (tendsto_const_nhds (x := r.val)).max hr
  have hv' : Tendsto (fun j => (v j).val) atTop (𝓝 1) := by
    simpa only [div_self r.property.ne'] using hmax.div_const r.val
  have hw' : Tendsto (fun j => (w j).val) atTop (𝓝 1) := by
    simpa only [div_self r.property.ne'] using! hmax.div hr r.property.ne'
  have he (j : ℕ) : Dilation.mesh (w j) (Dilation.mesh (u j) (a j)) =
      Dilation.mesh (v j) (Dilation.mesh r (a j)) := by
    apply Subtype.ext
    simp only [Dilation.mesh, w, v, ← mul_assoc, div_mul_cancel₀ _ r.property.ne',
      div_mul_cancel₀ _ (u j).property.ne']
  have hf := mesh_vanishing ha (u := fun _ => r) tendsto_const_nhds
  obtain ⟨hfix, hratio⟩ := fixed_mesh hν hS hp ha hl r
  obtain ⟨ht, hc⟩ := common_upper hν hS hp hf (mesh_vanishing ha hr) hfix hv hw hv' hw' he
  have hd := hc.mul hratio
  rw [one_mul] at hd
  refine ⟨ht, hd.congr' ?_⟩
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hf).eventually (probe_pos hν hS hp)]
    with j hj
  exact div_mul_div_cancel₀ hj.ne'

/-- Every mixed moment converges in the moved unit, with no further extraction. -/
theorem moving_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 r)) :
    HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Dilation.mesh (u j) (a j)))
      (act p r μ) :=
  Selection.probe_limit_of_tendsto hν hS hp (mesh_vanishing ha (tendsto_subtype_rng.mp hu))
    (moving_mesh hν hS hp ha hl hu).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
