module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! A conformal homogeneous cluster has a finite spherical source
part. Its value also occurs in the hemisphere expansion, with the
same subleading coefficient. The reciprocal realization is obtained
from this cluster alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical Critical.Interaction MeasureTheory Set Filter Real
open NonGaussian (betaChi)
open Peak.Curvature (HasPart)
open Loop.Source (hemisphere leading)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem finite_part (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    let F := freeEnergy hν hS hp hQ hs
    let d := 3-Δ
    let u := 2*π^2*d
    ∃ a b A f : ℝ, 0 ≤ A ∧
      Tendsto (fun t => F t - leading (1/d) (u*a/3) (u*b) t) atTop (𝓝 f) ∧
      HasPart (profile F d) f ∧
      ∀ᶠ t in atTop, |hemisphere (1/d) F t - (f + 2 / 3 * (u*b) * t ^ (1/d))| ≤
        4 / 3 * (u*A) * t ^ (-(1/d)) := by
  obtain ⟨_,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  obtain ⟨a,b,A,hA,he⟩ := expansion hν hS hp h hs hc
  obtain ⟨f,hf⟩ := Probe.finite_part hν hS hp hQ hs hc hA he
  exact ⟨a,b,A,f,hA,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
