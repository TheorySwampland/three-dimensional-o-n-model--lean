module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! Combining the thermal lower bound with physical band comparison
removes the magnetic semicontinuity input to lattice selection. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {D : FieldLaw 2 → Set ℝ} {r : FieldLaw 2 → ℕ}

/-- Thermal tests may treat a larger set than the actual bottoms.
The strict gap is needed only at the particular reference law. -/
theorem chart_tests_of_physical (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : Uniqueness.ThermalTests ν S p D)
    (hm : Thermal.Positive betaChi (Thermal.Unit.T ν) Thermal.m)
    (F : ↥(clusterLaws ν S p) → Threshold.Fiber) (h : Threshold.Physical F)
    (hD : ∀ P, (F P).bottoms ⊆ D P.val) (hr : ∀ P, r P.val = (F P).multiplicity)
    (hc : ∀ Q ∈ clusterLaws ν S p, 3 ∉ D Q →
      (∀ᶠ R in 𝓝[clusterLaws ν S p] Q, 3 ∉ D R ∧ r R = r Q) → HasChart ν S p Q) :
    Uniqueness.ChartTests ν S p D r := by
  refine ⟨?_, hc⟩
  intro Q hQ _
  let q : ↥(clusterLaws ν S p) := ⟨Q, hQ⟩
  obtain ⟨b, hb, hle⟩ := ht.gap hν hS hp hm hQ
  have hh : ∀ d ∈ (F q).bottoms, 3 < d :=
    fun d hd => hb.trans_le (hle d (hD q hd))
  change ∀ᶠ R in 𝓝[clusterLaws ν S p] q.val, r R ≤ r q.val
  rw [← map_nhds_subtypeVal q, eventually_map]
  filter_upwards [h.multiplicity_le hh] with R hR
  rwa [hr, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
