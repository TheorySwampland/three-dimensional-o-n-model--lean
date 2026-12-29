module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Observation.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! Strong limits of physical observations belong to the magnetic time-zero record
and to the interior observations of each open enlargement of their support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set Bornology UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (sampledInformation inside)
open Recovery.Plane.Footprint.Exterior (observations plane localize)
open Recovery.Plane.Footprint.Exterior.Grid (sites mem_sites)
open Recovery.Plane.Hole.Reduce (view)
open Recovery.Plane.Transport (embed)
open Recovery.Strong.Mesh (field)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))

omit [IsProbabilityMeasure ρ] in
/-- Strong convergence of the canonical projections gives membership in the limiting view. -/
theorem observations_of_projection {U : Ultrafilter ℕ} {A : ℕ → Set Site}
    {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun n => (view (r.mesh n) (A n)).starProjection (embed r.field x))
      U (𝓝 (embed r.field x))) :
    x ∈ observations r U A := by
  let y (n : ℕ) := (view (r.mesh n) (A n)).starProjection (embed r.field x)
  refine ⟨y,‖embed r.field x‖,.of_forall fun n => (view (r.mesh n) (A n)).norm_starProjection_apply_le _,
    .of_forall fun n => (view (r.mesh n) (A n)).starProjection_apply_mem _,fun w => ?_⟩
  rw [← (embed r.field).inner_map_map w x]
  exact tendsto_const_nhds.inner hx

/-- A strong limit of bounded observations on a common physical support is magnetic
and lies in each separated open enlargement of that support. -/
theorem observation_support {ι : Type*}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {ℱ : Ultrafilter ι} {j : ι → ℕ} (hℱ : Tendsto j ℱ atTop)
    {D : Set ℂ} (hD : IsBounded D) {W : ι → SpinConfiguration 2 → ℝ} {C : ℝ}
    (hW : ∀ p, Measurable[sampledInformation (a (j p)) D] (W p))
    (hC : ∀ p σ, |W p σ| ≤ C) {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun p => ∫ ξ, (W p (π (j p) ξ) - x (g ξ))^2 ∂ρ) ℱ (𝓝 0)) :
    x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure ∧
      ∀ E : Set ℂ, IsOpen E → closure D ⊆ E → x ∈ inside r E := by
  let U := ℱ.map j
  have hU : (U : Filter ℕ) ≤ atTop := hℱ
  let A (n : ℕ) := sites (a n) D
  have hObs : x ∈ observations r U A :=
    observations_of_projection r (observation_projection_tendsto r A hW hC hx)
  have hplane : ∀ᶠ n in U, ∀ x ∈ A n, x 0 = 0 :=
    .of_forall fun n x hx => (mem_sites.mp hx).1
  exact ⟨plane r hν hS ha hlim hμ hU hplane hObs,
    fun E hE hDE => localize r hν hS ha hlim hμ hU hD hE hDE hObs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
