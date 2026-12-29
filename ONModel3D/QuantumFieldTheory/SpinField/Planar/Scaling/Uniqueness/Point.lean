module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Cubic

/-! Selection from one regular law. The local argument may use the
actual displacement as part of its precision, so it is enough that it
identifies the cluster set at that law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical Filter MeasureTheory NonGaussian Thermal Selection Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber}

/-- As in the cubic input, except that a regular law without a cubic
bottom only has to be shown to be the unique cluster law. -/
structure PointInput (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (hS : IsRawField S)
    (F : ↥(clusterLaws ν S p) → Selection.Threshold.Fiber) : Prop where
  thermal : ThermalInput ν S p hS
  flow : ∃ k C, 0 < C ∧ Dose.Transport.Flow ν k C
  window : ∃ I : Type, Nonempty (Rank.Window F I)
  region : ∃ U : Set ↥(clusterLaws ν S p), IsOpen U ∧ U.Nonempty ∧
    (∀ X ∈ U, Rank.Regular F X → 3 ∈ (F X).bottoms → CubicTest ν S p X.val) ∧
    ∀ X ∈ U, Rank.Regular F X →
      (∀ᶠ Y in 𝓝 X, (F Y).multiplicity = (F X).multiplicity ∧ 3 ∉ (F Y).bottoms) →
      clusterLaws ν S p = {X.val}

theorem CubicInput.point (h : CubicInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) : PointInput ν S p hS F := by
  obtain ⟨U,hu,hu',hs,hchart⟩ := h.region
  exact ⟨h.thermal,h.flow,h.window,U,hu,hu',hs,fun X hX hr hn =>
    (HasChart.select (hchart X hX hr hn) hν hS hp X.property).2⟩

theorem PointInput.singleton (h : PointInput ν S p hS F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (q : RealTest) (hq : q ≠ 0) :
    ∃ μ : FieldLaw 2, clusterLaws ν S q = {μ} := by
  let := Equator.clusterLaws_metrizable hν hS hp
  let := isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hp)
  obtain ⟨U,hu,hu',hs,hpoint⟩ := h.region
  obtain ⟨_,⟨w⟩⟩ := h.window
  obtain ⟨X,hX,hx⟩ := w.regular.inter_open_nonempty U hu hu'
  have hr : Rank.Regular F X := hx
  obtain ⟨_,_,hC,hf⟩ := h.flow
  refine (full_limit_iff ν S hν hS q hq).2.2.2.1.mp
    ((full_limit_iff ν S hν hS p hp).2.2.2.1.mpr ⟨X.val,hpoint X hX hr ?_⟩)
  filter_upwards [hu.mem_nhds hX,hr.nearby,show ∀ᶠ Y in 𝓝 X,
    (F Y).multiplicity = (F X).multiplicity from hr] with Y hY hreg he
  exact ⟨he,fun h₃ => h.thermal.excludes_cubic hν hp hC hf (hs Y hY hreg h₃)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
end
