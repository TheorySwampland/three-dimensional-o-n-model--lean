module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Buffer

/-! A bounded subsequential weak observation of exact sampled sites
also belongs to the moving record along a free ultrafilter. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Selection

open Critical Scaling Filter MeasureTheory StatisticalMechanics Strong
open Transport (embed)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n))) (D : Set ℂ)

theorem subsequence_observation (k : ℕ → ℕ) (hk : StrictMono k) (C : ℝ) (hC : 0 < C)
    (W : ℕ → SpinConfiguration 2 → ℝ)
    (hW : ∀ n, Measurable[Contact.sampledInformation (a (k n)) D] (W n))
    (hb : ∀ n σ, |W n σ| ≤ C)
    (f : ℕ → Lp ℝ 2 ρ) (hf : ∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n))
    (y : Lp ℝ 2 μ.toMeasure)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      y ∈ observations r U (fun i => Grid.sites (a i) D) := by
  let U₀ : Ultrafilter ℕ := Ultrafilter.of atTop
  let U := U₀.map k
  let g := Function.extend k f (fun _ => (0 : Lp ℝ 2 ρ))
  have hu₀ : (U₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : (U : Filter ℕ) ≤ atTop :=
    (Filter.map_mono hu₀).trans hk.tendsto_atTop
  have hg (n : ℕ) : g (k n) = f n := hk.injective.extend_apply f _ n
  have hnorm (n : ℕ) : ‖f n‖ ≤ C := by
    have hb' : ∀ᵐ ξ ∂ρ, ‖f n ξ‖ ≤ C := (hf n).mono fun ξ hξ => by
      rw [hξ,Real.norm_eq_abs]
      exact hb n (π (k n) ξ)
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hC.le hb'
  have hmem (n : ℕ) : f n ∈ Hole.Reduce.view (r.mesh (k n)) (Grid.sites (a (k n)) D) := by
    have hm : Measurable[Cell.information (Grid.sites (a (k n)) D)] (W n) := hW n
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,(hm.comp (comap_measurable (π (k n)))).stronglyMeasurable,hf n⟩
  refine ⟨U,hu,g,C,?_,?_,?_⟩
  · exact eventually_map.mpr (.of_forall fun n => by simpa only [hg] using hnorm n)
  · exact eventually_map.mpr (.of_forall fun n => by simpa only [hg] using hmem n)
  · intro x
    change Filter.map (fun i => ⟪embed r.field x,g i⟫) (Filter.map k (U₀ : Filter ℕ)) ≤ 𝓝 ⟪x,y⟫
    rw [Filter.map_map]
    exact ((hw x).mono_left hu₀).congr fun n => by simp only [Function.comp_apply,hg]

theorem buffered (E : Set ℂ)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      (observations r U (fun i => Grid.sites (a i) D) : Set (Lp ℝ 2 μ.toMeasure)) ⊆
        closure (Contact.inside r E)) :
    Equator.Contact.Outer.BufferedLimit r D E := by
  intro k hk C hC W hW hb f hf y hw
  obtain ⟨U,hu,hy⟩ := subsequence_observation r D k hk C hC W hW hb f hf y hw
  exact h U hu hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Selection
end
