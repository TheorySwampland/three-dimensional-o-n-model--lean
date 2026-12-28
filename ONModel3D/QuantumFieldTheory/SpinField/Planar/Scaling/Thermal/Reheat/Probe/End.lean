module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Standard

/-! Endpoint tests on the genuine heated sequence. The comparison of
free and whole walls and the reconstruction of the shrinking insertion
are supplied by the same original-lattice measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

def End (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S) : Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
        (∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
          BlockTests (Unit.T ν) 1 u h.pos V) ∧
        Trial S (h.lattice hS) P η (Unit.T ν) 1 u h.pos

theorem End.endpointTests {hS : IsRawField S} (he : End ν S p hS)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) :
    EndpointTests ν S p hS := by
  intro u Q P h hz hn η C hη hη' hC hg ho
  obtain ⟨hb,ht⟩ := he u Q P h hz hn η C hη hη' hC hg ho
  exact ⟨hb,ht.probes hS h hT zero_lt_one hz (axis_limit hν hS hp h hT zero_le_one)
    ho hg.growth (inv_pos.mpr (zero_lt_one.trans_le hC))⟩

theorem End.of_recovery {hS : IsRawField S} (he : End ν S p hS)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) :
    EndpointTests ν S p hS :=
  he.endpointTests hν hp (hr.tendsto_T hν hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
