module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Rigid (Measured axialUnit axialUnit_limit normalizedLaw Growth)
open Recovery.Plane (Realization)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time.Light.Plane (nested_le)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "Ξ" => Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : Spacing} {C : ℝ}

/-- The physical vacuum sector is exhausted by the magnetic embedding
on one realization of each visiting mesh. -/
def Exhausts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (Q : FieldLaw 2) : Prop :=
  ∀ (a : ℕ → Spacing) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (axialUnit hν) (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2)),
    ∃ (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ)
      (π : ℕ → Ξ → Ω) (G : Ξ → Field 2)
      (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
        (fun i => Recovery.Strong.Mesh.field S (axialUnit hν) (a i)))
      (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ)) (t : ℕ → ℝ)
      (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹),
      Function.Surjective (j q hν hS ha hl hn hu (nested_le U hW) ht he)

/-- The intermediate wall can be chosen separately on each sequence.
Its physical half-width has a limit strictly inside the unit sphere. -/
def Middle (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (C : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∃ (N : ℕ → ℕ) (d : ℝ), R.val < d ∧ d < 1/4 ∧
      Tendsto (fun i => (sampleMesh R (r i)).val * (N i : ℝ)) atTop (𝓝 d) ∧
      ∀ (X : ∀ i, Wall.Test (r i)) (M : ℝ), 0 ≤ M →
        (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
        Signed ν (fun i => (X i).val) N (C*M)

theorem returns (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1/4096) (hC : 0 ≤ C)
    (hJ : Exhausts hν hS Q) (h : Middle ν S p Q R C) : Returns hν S p Q R (2/R.val) C := by
  intro r hr hl
  let a := sampleMesh R ∘ r
  have ha : Vanishing a := (vanishing R).comp hr
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)).1
  have hn := (Letter.Packet.Field.Plane.source s hν hS hp hQ).2
  obtain ⟨ρ,hρ,π,G,q,U,W,t,hu,hW,ht,he,hj⟩ := hJ a ha hv hn
  obtain ⟨N,d,hd,hd',han,hh⟩ := h r hr hl
  exact relay hν hS ha q hv hn hu hW ht he hj s hr ((radius_limit R).comp hr)
    R.property hR han hd' hp hQ hl hC hd hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
