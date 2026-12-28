module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Compact

/-! Selection using only the magnetic heat window and a test at the
single energy three. One may work on any nonempty open part of the
cluster set. Other nonmagnetic energies need not be transported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical Filter MeasureTheory NonGaussian Thermal Selection Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S} {Q : FieldLaw 2}
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}

/-- A single realization, with separate filters for lattice length
and point width. The source energy is fixed at exactly three. -/
def CubicTest (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∃ (u : ℕ → ℕ) (h : Realizes ν S p u Q) (ι κ : Type) (l : Filter ι) (m : Filter κ)
    (j : ι → ℕ) (P : ℝ × κ × ι → Exclusion.Wall.Pair),
    l.NeBot ∧ m.NeBot ∧ Exclusion.Sources l m j h P 3

theorem ThermalInput.excludes_cubic (h : ThermalInput ν S p hS)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    {k : ℕ} {C : ℝ} (hC : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (hc : CubicTest ν S p Q) : False := by
  obtain ⟨_,hr,_,_,_,_,_,_,hl,hm,hs⟩ := hc
  exact h.exclude hν hp hr (hs.wall h.bond hν hp h.heated.twist hC hf (by norm_num) le_rfl)

/-- Only the laws in the chosen open set whose magnetic multiplicity
is locally constant have to supply positive sources and a chart. -/
structure CubicInput (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S)
    (F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber) : Prop where
  thermal : ThermalInput ν S p hS
  flow : ∃ k C, 0 < C ∧ Dose.Transport.Flow ν k C
  window : ∃ I : Type, Nonempty (Rank.Window F I)
  region : ∃ U : Set ↥(clusterLaws ν S p), IsOpen U ∧ U.Nonempty ∧
    (∀ X ∈ U, Rank.Regular F X → 3 ∈ (F X).bottoms → CubicTest ν S p X.val) ∧
    ∀ X ∈ U, Rank.Regular F X →
      (∀ᶠ Y in 𝓝 X, (F Y).multiplicity = (F X).multiplicity ∧ 3 ∉ (F Y).bottoms) →
      HasChart ν S p X.val

theorem CubicInput.select (h : CubicInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) :
    ∃ μ, HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ ∧ clusterLaws ν S p = {μ} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  obtain ⟨U,hu,hu',hs,hchart⟩ := h.region
  obtain ⟨_,⟨w⟩⟩ := h.window
  obtain ⟨X,hX,hx⟩ := w.regular.inter_open_nonempty U hu hu'
  have hr : Rank.Regular F X := hx
  obtain ⟨_,_,hC,hf⟩ := h.flow
  refine ⟨X.val,HasChart.select (hchart X hX hr ?_) hν hS hp X.property⟩
  filter_upwards [hu.mem_nhds hX, hr.nearby, show ∀ᶠ Y in 𝓝 X,
    (F Y).multiplicity = (F X).multiplicity from hr] with Y hY hreg he
  exact ⟨he,fun h₃ => h.thermal.excludes_cubic hν hp hC hf (hs Y hY hreg h₃)⟩

theorem CubicInput.singleton (h : CubicInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (q : RealTest) (hq : q ≠ 0) :
    ∃ μ : FieldLaw 2, clusterLaws ν S q = {μ} := by
  obtain ⟨Q, _, hx⟩ := h.select hν hp
  exact (full_limit_iff ν S hν hS q hq).2.2.2.1.mp
    ((full_limit_iff ν S hν hS p hp).2.2.2.1.mpr ⟨Q, hx⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
