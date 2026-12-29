module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Chart

/-! Select on the actual symmetric radial space. Only a pointwise set
of possible nonmagnetic bottom energies is used. No comparison map
from the magnetic space into a family of physical spaces is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical Filter MeasureTheory Set Thermal Selection
open NonGaussian (betaChi)
open Rank Rank.Radial
open Selection.Threshold (level)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (B : ↥(clusterLaws ν S p) → Set ℝ)
    {U : Set ↥(clusterLaws ν S p)} (hu : IsOpen U) (hne : U.Nonempty)

include hν hS hp d hu hne

/-- On a nonempty piece the same two pairs of spectral cuts work at
all laws, and none has a nonmagnetic bottom at three. The tests are
only needed where the measured endpoint rank is locally constant. -/
theorem ThermalInput.regular_piece (ht : ThermalInput ν S p hS)
    {k : ℕ} {C : ℝ} (hC : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (hs : ∀ x ∈ U, (∀ᶠ y in 𝓝 x, Radial.count d (symmetric hν hS hp d) y =
      Radial.count d (symmetric hν hS hp d) x) → 3 ∈ B x → CubicTest ν S p x.val) :
    ∃ x ∈ U, ∃ g : Projection.Regular (step d) (symmetric hν hS hp d) 3 x,
      ∃ V : Set ↥(clusterLaws ν S p), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ y ∈ V, Radial.count d (symmetric hν hS hp d) y =
          Radial.count d (symmetric hν hS hp d) x ∧ 3 ∉ B y ∧
          ∃ r : Projection.Regular (step d) (symmetric hν hS hp d) 3 y,
            r.q = g.q ∧ r.r = g.r ∧ r.M = g.M := by
  obtain ⟨x,hx,g,V,ho,hv,hsub,hreg⟩ := Measured.region hν hS hp d hu hne
  refine ⟨x,hx,g,V,ho,hv,hsub,fun y hy => ?_⟩
  obtain ⟨hm,_,_,r,hr⟩ := hreg y hy
  refine ⟨hm,fun h₃ => ht.excludes_cubic hν hp hC hf (hs y (hsub hy) ?_ h₃),r,hr⟩
  exact r.endpoint

/-- Only one analytic chart is used. Its real orthonormal basis can be
read from projected spin words at the chosen law, in any finite rank. -/
theorem select_regular (ht : ThermalInput ν S p hS)
    {k : ℕ} {C : ℝ} (hC : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (hs : ∀ x ∈ U, (∀ᶠ y in 𝓝 x, Radial.count d (symmetric hν hS hp d) y =
      Radial.count d (symmetric hν hS hp d) x) → 3 ∈ B x → CubicTest ν S p x.val)
    (hc : ∀ x ∈ U, Projection.Regular (step d) (symmetric hν hS hp d) 3 x →
      (∀ᶠ y in 𝓝 x, Radial.count d (symmetric hν hS hp d) y =
        Radial.count d (symmetric hν hS hp d) x ∧ 3 ∉ B y) →
      Projection.Preparation (step d x) (symmetric hν hS hp d x ⊓ level (step d x) 3)
        (template d x) {3} → HasChart ν S p x.val) :
    ∃ Q, HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨x,hx,g,V,ho,hv,_,hreg⟩ := ht.regular_piece hν hS hp d B hu hne hC hf hs
  obtain ⟨b⟩ := Measured.cubic hν hS hp d x
  refine ⟨x.val,(hc x hx g ?_ b).select hν hS hp x.property⟩
  filter_upwards [ho.mem_nhds hv] with y hy
  exact ⟨(hreg y hy).1,(hreg y hy).2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
end
