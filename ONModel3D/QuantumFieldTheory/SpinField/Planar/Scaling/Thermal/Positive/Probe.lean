module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Extraction at the critical XY law in `xy-cft/uniqueness.md` (6).
The sequence tending to zero is selected before the probe limit, and
the same integer lengths determine both the rate and the spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ}

theorem eventually_rate_nonneg (hT : Tendsto T atTop atTop) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n in atTop, 0 ≤ rate betaChi T m n q := by
  filter_upwards [eventually_temperature_mem Threshold.betaChi_pos hT hq] with n hn
  exact mul_nonneg (Nat.cast_nonneg _) (m_nonneg (Set.Ioo_subset_Ioc_self hn))

/-- A failure of (6) gives a critical cluster law with convergence of
every mixed moment along the reciprocal lengths witnessing that failure. -/
theorem exists_probe_of_not_positive (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hT : Tendsto T atTop atTop)
    (hneg : ¬ Positive betaChi T m) :
    ∃ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (Q : FieldLaw 2), StrictMono u ∧
      Q ∈ clusterLaws ν S p ∧
      HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q ∧
      Tendsto (fun i => rate betaChi T m (u i) 1) atTop (𝓝 0) := by
  obtain ⟨u, hu, hz⟩ := (not_positive_iff (eventually_rate_nonneg hT zero_lt_one)).mp hneg
  have hs : StrictMono (fun i : ℕ => i + 1) := strictMono_id.add_const 1
  have hv := hu.comp hs
  have hvp : ∀ i, 0 < u (i + 1) := fun i => Nat.zero_lt_of_lt (hu (Nat.succ_pos i))
  have ha := vanishing_reciprocal hv hvp
  obtain ⟨k, Q, hk, hl, _⟩ := probe_extract hν hS hp ha
  exact ⟨_, fun i => hvp (k i), Q, hv.comp hk, ⟨_, ha.subseq hk, hl.1⟩, hl,
    hz.comp (hs.comp hk).tendsto_atTop⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
