module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe

/-! Forward budgets on the physical cluster set give the two inputs
for the stationary argument directly. The bound need not be the same
on distinct orbits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Potential Set
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {δ : FieldLaw 2 → ℝ} {φ : FieldLaw 2 → ℝ≥0∞}

theorem probe_extended (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hl : LowerSemicontinuousOn φ (clusterLaws ν S p))
    (hf : ∀ μ ∈ clusterLaws ν S p, Total.remaining (timeAct p) φ μ ≠ ∞)
    (hn : ∀ μ ∈ clusterLaws ν S p, 0 ≤ δ μ)
    (hz : ∀ μ ∈ clusterLaws ν S p, 0 < δ μ ↔ 0 < φ μ)
    (he : ∀ μ ∈ clusterLaws ν S p, φ μ ≠ ∞ → δ μ = (φ μ).toReal) :
    let m := Total.potential (timeAct p) φ
    Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  have := clusterLaws_metrizable hν hS hp
  have hi (μ : FieldLaw 2) (hμ : μ ∈ clusterLaws ν S p) := timeAct_mem hν hS hp hμ
  have hc (μ : FieldLaw 2) (hμ : μ ∈ clusterLaws ν S p) := continuous_timeAct hν hS hp hμ
  exact ⟨Total.increment hi (fun _ hμ => timeAct_zero hν hS hp hμ)
    (fun _ hμ => timeAct_add hν hS hp hμ) hc hl hf hn hz he,
    Total.upper_potential hi hc (continuousOn_timeAct hν hS hp) hl hf⟩

theorem probe_total (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : ∀ μ ∈ clusterLaws ν S p, 0 ≤ δ μ)
    (hl : LowerSemicontinuousOn δ (clusterLaws ν S p))
    (hf : ∀ μ ∈ clusterLaws ν S p,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (δ (timeAct p t μ))) ≠ ∞) :
    ∃ m, Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  have hc : LowerSemicontinuousOn (fun μ => ENNReal.ofReal (δ μ)) (clusterLaws ν S p) := by
    intro μ hμ b hb
    have hbt := (lt_of_lt_of_le hb le_top).ne
    have hb' : b.toReal < δ μ :=
      (ENNReal.toReal_lt_of_lt_ofReal hb)
    filter_upwards [hl μ hμ _ hb'] with η hη
    exact (ENNReal.ofReal_toReal hbt).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hη)
  exact ⟨_, probe_extended hν hS hp hc hf hn
    (fun _ _ => ENNReal.ofReal_pos.symm) (fun μ hμ _ => (ENNReal.toReal_ofReal (hn μ hμ)).symm)⟩

open Filter

theorem probe_secant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ)
    (hb : ∀ μ ∈ clusterLaws ν S p, ∃ B : ℝ, ∀ N : ℕ, ∃ᶠ n in atTop,
      ∫ u in Ioc (0 : ℝ) N, H.field n (timeAct p u μ) ≤ B) :
    let m := Total.potential (timeAct p) (slope H.field)
    Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  refine probe_extended hν hS hp (H.lowerSemicontinuousOn hν hS hp) ?_
    (fun _ hμ => H.nonneg hμ) (fun _ hμ => H.pos_iff hμ) ?_
  · intro μ hμ
    obtain ⟨B, hB⟩ := hb μ hμ
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Total.remaining_le hν hS hp H hμ hB)
  · intro μ hμ hfin
    rw [H.value μ hμ, Potential.deficit, ite_eq_right hfin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
