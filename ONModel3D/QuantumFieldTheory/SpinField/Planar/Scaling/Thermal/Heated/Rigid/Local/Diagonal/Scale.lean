module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! Keep the ambient row while extracting the critical magnetic law
at an arbitrary diverging sublinear radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory Stress
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

theorem Sequence.subscale (s : Sequence ν) (b : Insertion.Base ν S hS p)
    {v u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (hl : Tendsto u atTop atTop)
    (ht : Tendsto (fun i => (u i:ℝ) / s.n (v i)) atTop (𝓝 0)) :
    ∃ (j : ℕ → ℕ) (Q : FieldLaw 2) (m : Horizon.Scale ν S hS p Q),
      StrictMono j ∧ m.u = u ∘ j ∧ m.n = s.n ∘ v ∘ j := by
  obtain ⟨k,hk,hk'⟩ := strictMono_subseq_of_tendsto_atTop hl
  obtain ⟨a,Q,ha,hQ,_⟩ :=
    probe_extract b.free hS b.nonzero (vanishing_reciprocal hk' (fun i => hu (k i)))
  have hj := hk.comp ha
  exact ⟨k ∘ a,Q,⟨b,u ∘ k ∘ a,s.n ∘ v ∘ k ∘ a,fun i => hu _,fun i => s.pos _,
    ⟨hk'.comp ha,hQ⟩,ht.comp hj.tendsto_atTop⟩,hj,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
