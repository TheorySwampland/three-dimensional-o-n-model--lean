module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport

/-! The magnetic scalar limit commutes with a transported conditional projection even
when the input scalar depends on the full index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar

open Critical Filter MeasureTheory
open Plane.Bridge (Config)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Transport (embed record pulled_le project_sample)
open UniqueCFT.Entropy.Kosaki (projection_dist_le)
open scoped Topology

/-- A transported record preserves strong magnetic scalar convergence under conditioning. -/
theorem project {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ} {F : ℕ → Config → Field 2}
    (r : Realization ρ ν.toMeasure μ π g F) {D : ℕ → MeasurableSpace Config}
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ ν.toMeasure μ π g D J)
    (hj : Tendsto j V atTop) (hf : Scalar ρ μ π g j V f) (hfM : ∀ p, MemLp (f p) 2 ν.toMeasure) :
    Scalar ρ μ π g j V (fun p => ν.toMeasure[f p | D (j p)]) := by
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  obtain ⟨x,hx⟩ := (iff_lift r.mesh r.field hfM).mp hf
  let I (n : ℕ) := record ρ (pulled_le (r.mesh n) (hD.le n))
  let x₀ := embed r.field x
  let y := (record μ.toMeasure hD.limit).starProjection x
  let u := lift r.mesh j hfM
  let q (p : ι) := (I (j p)).starProjection (u p)
  have hq (p : ι) : ⇑(q p) =ᵐ[ρ] ν.toMeasure[f p | D (j p)] ∘ π (j p) :=
    project_sample (r.mesh (j p)) (hD.le (j p)) (lift_ae r.mesh j hfM p) (hfM p)
  have hbase : Tendsto (fun n => (I n).starProjection x₀) atTop (𝓝 (embed r.field y)) :=
    r.germ_limit (J := ⟨J,hD.limit⟩) hD (u := fun _ => x₀) (x := x) tendsto_const_nhds
  refine (iff_tendsto r.field hq).mpr ⟨y,tendsto_of_tendsto_of_dist (hbase.comp hj) ?_⟩
  have hdist : Tendsto (fun p => dist x₀ (u p)) V (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp hx).congr fun p => dist_comm (u p) x₀
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => projection_dist_le (I (j p)) x₀ (u p)) hdist

/-- A magnetic scalar already conditioned on a larger record may be conditioned
directly on any smaller transported record. -/
theorem project_of_le {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ} {F : ℕ → Config → Field 2}
    (r : Realization ρ ν.toMeasure μ π g F) {D B : ℕ → MeasurableSpace Config}
    (hD : ∀ n, D n ≤ MeasurableSpace.pi) {J : MeasurableSpace (Field 2)}
    (hB : Transports ρ ν.toMeasure μ π g B J) (hBD : ∀ n, B n ≤ D n)
    (hj : Tendsto j V atTop) (hf : Scalar ρ μ π g j V (fun p => ν.toMeasure[f p | D (j p)]))
    (hfM : ∀ p, MemLp (f p) 2 ν.toMeasure) :
    Scalar ρ μ π g j V (fun p => ν.toMeasure[f p | B (j p)]) := by
  have h := project r hB hj hf (fun p => (hfM p).condExp one_le_two)
  exact h.congr r.mesh (.of_forall fun p => condExp_condExp_of_le (hBD (j p)) (hD (j p)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar
end
