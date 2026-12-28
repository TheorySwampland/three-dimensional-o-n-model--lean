module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! The physical heat step on each magnetic cluster space.
The spaces and spectra are allowed to depend on the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Spectrum}
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

/-- Choose one normalized radial expansion per cluster law. Each
integer subsequence realizing that law gives the same separated data. -/
theorem expansions (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) :
    ∃ (δ : ↥(clusterLaws ν S p) → ℝ) (s : ↥(clusterLaws ν S p) → Spectrum),
      Nonempty (∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (δ x) (s x)) := by
  have hex (x : ↥(clusterLaws ν S p)) :
      ∃ a b, Nonempty (Bond.Radial x.val a b) := by
    obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
    obtain ⟨_,_,a,b,_,hd,_⟩ := hb u hu.pos x.val hu.strict hu.limit
    exact ⟨a,b,hd⟩
  choose a b h using hex
  exact ⟨a,b,⟨fun x => Classical.choice (h x)⟩⟩

abbrev H (x : ↥(clusterLaws ν S p)) := Space (magneticExtension (d x).K) (Δ x)

def step (x : ↥(clusterLaws ν S p)) : H d x →L[ℝ] H d x :=
  flow (magneticExtension (d x).K) (Δ x) (Real.exp (-1))

theorem unit_time : UnitRadius (Real.exp (-1)) :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩

theorem heat (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (x : ↥(clusterLaws ν S p)) : Cut.Heat (step d x) := by
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hu
  have ho := Dose.Sphere.orbit (d x) hν hS hp hu
  refine Cut.Heat.of_compact (flow_symm hc ho unit_time)
    ((step d x).opNorm_le_bound zero_le_one fun v => ?_)
    (Dose.Sphere.compact (d x) hν hp hb ht hu one_pos)
  rw [one_mul]; exact flow_contract hc ho unit_time v

theorem finite_band (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (x : ↥(clusterLaws ν S p)) (a : ℝ) : FiniteDimensional ℝ (band (step d x) a) := by
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  exact Dose.Sphere.bands (d x) hν hp hb ht hu a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
end
