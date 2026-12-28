module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Multiplicity

/-! Spectral input to selection on the actual probe cluster set.
Only the cluster laws carry physical spaces. The ambient functions
of laws need agree with their spectral values only there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory TopologicalSpace
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- At a cluster law without a cubic nonmagnetic bottom the same
exclusion persists locally and the magnetic multiplicity cannot increase. -/
theorem open_piece_of_bands (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (D : FieldLaw 2 → Set ℝ) (m : FieldLaw 2 → ℕ)
    (F : ↥(clusterLaws ν S p) → Threshold.Fiber) (h : Threshold.Stable F)
    (hD : ∀ P, D P.val = (F P).bottoms) (hm : ∀ P, m P.val = (F P).multiplicity) :
    ∀ P ∈ clusterLaws ν S p, 3 ∉ D P →
      ∀ᶠ R in 𝓝[clusterLaws ν S p] P, 3 ∉ D R ∧ m R ≤ m P := by
  let := Equator.clusterLaws_metrizable hν hS hp
  intro P hP hne
  let q : ↥(clusterLaws ν S p) := ⟨P, hP⟩
  have hq : 3 ∉ (F q).bottoms := by
    rw [← hD]
    exact hne
  have ho := (h.isOpen_avoiding 3).mem_nhds hq
  have hu := (upperSemicontinuousAt_iff.mp (h.upperSemicontinuousAt hq))
    _ (Nat.lt_succ_self _)
  change ∀ᶠ R in 𝓝[clusterLaws ν S p] q.val, 3 ∉ D R ∧ m R ≤ m q.val
  rw [← map_nhds_subtypeVal q, eventually_map]
  filter_upwards [ho, hu] with R hr hle
  rw [hD, hm, hm]
  exact ⟨hr, Nat.le_of_lt_succ hle⟩

/-- If the whole cluster set has no cubic bottom, the separation from
three is uniform over laws and over all the occurring nontrivial charges. -/
theorem uniform_gap_of_bands (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (D : FieldLaw 2 → Set ℝ)
    (F : ↥(clusterLaws ν S p) → Threshold.Fiber) (h : Threshold.Stable F)
    (hD : ∀ P, D P.val = (F P).bottoms)
    (hne : ∀ P ∈ clusterLaws ν S p, 3 ∉ D P) :
    ∃ δ > (0 : ℝ), ∀ P ∈ clusterLaws ν S p, ∀ d ∈ D P, δ ≤ |d - 3| := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  have hn (P : ↥(clusterLaws ν S p)) : 3 ∉ (F P).bottoms := by
    rw [← hD]
    exact hne P P.property
  obtain ⟨δ, hδ, hle⟩ := h.uniform_gap hn
  refine ⟨δ, hδ, fun P hP d hd => hle ⟨P, hP⟩ d ?_⟩
  rw [← hD]
  exact hd

/-- Selection from a single law without a cubic bottom and a chart
construction at locally constant multiplicity. -/
theorem select_of_bands (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (D : FieldLaw 2 → Set ℝ) (m : FieldLaw 2 → ℕ)
    (F : ↥(clusterLaws ν S p) → Threshold.Fiber) (h : Threshold.Stable F)
    (hD : ∀ P, D P.val = (F P).bottoms) (hm : ∀ P, m P.val = (F P).multiplicity)
    (hex : ∃ P ∈ clusterLaws ν S p, 3 ∉ D P)
    (hc : ∀ P ∈ clusterLaws ν S p, 3 ∉ D P →
      (∀ᶠ R in 𝓝[clusterLaws ν S p] P, 3 ∉ D R ∧ m R = m P) → HasChart ν S p P) :
    ∃ P, HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} :=
  select_of_open_piece hν hS hp D m hex (open_piece_of_bands hν hS hp D m F h hD hm) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
