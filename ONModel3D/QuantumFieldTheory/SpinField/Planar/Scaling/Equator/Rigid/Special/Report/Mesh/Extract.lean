module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization

/-! Select a conversion only after choosing the physical width.
One such selection suffices for all root positions and displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical NonGaussian MeasureTheory Filter Stress
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hu : 0 < line Q 1) (Δ : ℝ) (a : Spacing) (ha : a.val ≤ 1/2) :
    let z := Collision.adjust (normalizer Q hu) (probeUnit ν S p)
    ∃ (g : ℕ → ℕ) (c : ℝ), StrictMono g ∧
      HasFieldLimit atTop (fun i => law ν S z (mesh (n (g i)))) (normalizedLaw Q) ∧
      Tendsto (fun i => conversion ν z (mesh (n (g i))) ((n (g i):ℝ)*a.val))
        atTop (𝓝 (c * a.val^(Δ-3))) := by
  intro z
  obtain ⟨C,_,hh⟩ := conversion_bound hν hS hp (normalizer Q hu) a.property ha
  have hb : ∀ᶠ i in atTop,
      conversion ν z (mesh (n i)) ((n i:ℝ)*a.val) ∈ Set.Icc 0 C := hn.eventually hh
  obtain ⟨b,_,g,hg,ht⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  refine ⟨g,b / a.val^(Δ-3),hg,normalized_limit hν hS hp
    (mesh_vanishing.comp (hn.comp hg.tendsto_atTop)) (hl.comp hg.tendsto_atTop) hu,?_⟩
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos a.property _).ne']
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
