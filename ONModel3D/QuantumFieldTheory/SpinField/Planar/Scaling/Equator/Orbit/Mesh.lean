module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Pull
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation

/-! Transfer a weak limit and a unit ratio together. The comparison law
on the new mesh need not have been chosen in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

theorem mesh_vanishing (ha : Vanishing a) {x : ℝ}
    (hu : Tendsto (fun j => (u j).val) atTop (𝓝 x)) :
    Vanishing (fun j => Dilation.mesh (u j) (a j)) := by
  have h := hu.mul (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha)
  rw [mul_zero] at h
  exact h

private theorem normalize_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Vanishing b)
    {X : ℕ → FieldLaw 2} {c : ℕ → ℝ}
    (ht : Tendsto X atTop (𝓝 η)) (hn : 0 < deviation p η)
    (hc : ∀ᶠ j in atTop, 0 < c j ∧
      X j = (law ν S (probeUnit ν S p) (b j)).map (fun ω => c j • ω)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (b j)) atTop (𝓝 (normalize p η)) ∧
      Tendsto c atTop (𝓝 (deviation p η)) := by
  have hz : η.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro h
    simp [deviation, h] at hn
  suffices h : Tendsto (fun j => (law ν S (probeUnit ν S p) (b j), c j)) atTop
      (𝓝 (normalize p η, deviation p η)) from ⟨h.fst_nhds, h.snd_nhds⟩
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  have hv : Vanishing (b ∘ k) := hb.comp hk
  obtain ⟨l, ρ, hl, hlaw, _, hunit⟩ := probe_extract hν hS hp hv
  have hkl := hk.comp hl.tendsto_atTop
  obtain ⟨d, hd, he⟩ := ratio_limit (ht.comp hkl) hlaw.1 hz hunit (hkl.eventually hc)
  have hρ : deviation p ρ = 1 := by rw [deviation, hunit, Real.sqrt_one]
  refine ⟨l, ?_⟩
  rw [(he d).mpr rfl, normalize_map_smul hρ d.property, deviation_map_smul p ρ d.property.le,
    hρ, mul_one]
  exact hlaw.1.prodMk_nhds hd

/-- The scale ratio is the standard deviation of the pulled law multiplied
by the relative cell volume. The same sequence gives the new normalized law. -/
private theorem transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) {x : ℝ}
    (hu : Tendsto (fun j => (u j).val) atTop (𝓝 x))
    (ht : Tendsto (fun j => pullLaw (u j) (law ν S (probeUnit ν S p) (a j))) atTop (𝓝 η))
    (hn : 0 < deviation p η) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (Dilation.mesh (u j) (a j))) atTop
      (𝓝 (normalize p η)) ∧
    Tendsto (fun j => probeNorm ν S p (Dilation.mesh (u j) (a j)) / probeNorm ν S p (a j))
      atTop (𝓝 (x ^ 3 * deviation p η)) := by
  let b j := Dilation.mesh (u j) (a j)
  have hb : Vanishing b := mesh_vanishing ha hu
  let c j := probeNorm ν S p (b j) / probeNorm ν S p (a j) / (u j).val ^ 3
  have hc : ∀ᶠ j in atTop, 0 < c j ∧
      pullLaw (u j) (law ν S (probeUnit ν S p) (a j)) =
        (law ν S (probeUnit ν S p) (b j)).map (fun ω => c j • ω) := by
    have hpos := probe_pos hν hS hp
    filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hpos,
      (Ratio.tendsto_atBot_of_vanishing hb).eventually hpos] with j hj hk
    exact ⟨div_pos (div_pos hk hj) (pow_pos (u j).property 3),
      Dilation.map_pull hS (u j) (a j) hj hk⟩
  obtain ⟨hl, hr⟩ := normalize_limit hν hS hp hb ht hn hc
  refine ⟨hl, ((hu.pow 3).mul hr).congr fun j => ?_⟩
  exact mul_div_cancel₀ _ (pow_ne_zero 3 (u j).property.ne')

theorem fixed_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)) (r : Spacing) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (Dilation.mesh r (a j))) atTop (𝓝 (act p r μ)) ∧
    Tendsto (fun j => probeNorm ν S p (Dilation.mesh r (a j)) / probeNorm ν S p (a j))
      atTop (𝓝 (gain p r μ)) :=
  transport hν hS hp ha (u := fun _ => r) tendsto_const_nhds (tendsto_pullLaw hl r)
    (deviation_pull_pos hp (cluster_unit hν hS hp ⟨a, ha, hl⟩).1 r)

theorem above (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ))
    (hle : ∀ j, 1 ≤ (u j).val) (hu : Tendsto (fun j => (u j).val) atTop (𝓝 1)) :
    Tendsto (fun j => law ν S (probeUnit ν S p) (Dilation.mesh (u j) (a j))) atTop (𝓝 μ) ∧
    Tendsto (fun j => probeNorm ν S p (Dilation.mesh (u j) (a j)) / probeNorm ν S p (a j))
      atTop (𝓝 1) := by
  have hv := deviation_eq_one hν hS hp (μ := μ) ⟨a, ha, hl⟩
  have ht := transport hν hS hp ha hu (tendsto_pullLaw_above hl hle hu) (zero_lt_one.trans_eq hv.symm)
  rwa [normalize_eq hv, hv, one_pow, one_mul] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
