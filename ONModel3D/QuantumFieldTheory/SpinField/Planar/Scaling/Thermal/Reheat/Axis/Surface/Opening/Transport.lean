module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! Transport of conditional means on a coupling of changing thermal
rows. Orthogonal projection on the coupling gives the same criterion
for every convergent sequence of inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery.Plane.Transport
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Contact (sampledInformation)
open UniqueCFT.Entropy.Kosaki (GermLimit projection_tendsto_of_dense projection_dist_le)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Along every strongly convergent sequence of readings, conditioning on
the row record converges to conditioning on the limiting record. -/
structure ProjectionTransport {E : Type*} [w : MeasurableSpace E]
    (ρ : Measure Ξ) (b : ℕ → Band) (μ : Measure E)
    (π : ℕ → Ξ → Config) (G : Ξ → E)
    (D : ℕ → MeasurableSpace Config) (J : MeasurableSpace E) : Prop where
  le : ∀ n, D n ≤ (inferInstance : MeasurableSpace Config)
  limit : J ≤ w
  project : ∀ {X : E → ℝ} {Z : ℕ → Config → ℝ},
    MemLp X 2 μ → (∀ n, MemLp (Z n) 2 (XY.freeState (b n)).toMeasure) →
    Square ρ (fun n => Z n ∘ π n) (X ∘ G) →
    Square ρ (fun n => (XY.freeState (b n)).toMeasure[Z n | D n] ∘ π n)
      (μ[X | J] ∘ G)

abbrev Transports (ρ : Measure Ξ) (b : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (D : ℕ → MeasurableSpace Config) :=
  ProjectionTransport ρ b μ.toMeasure π G D

/-- Regularity of the thermal exterior of a planar set. -/
abbrev Regular (ρ : Measure Ξ) (b : ℕ → Band) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (Y : Set ℂ) :=
  Transports ρ b μ π G (fun i => sampledInformation (a i) Yᶜ)
    (Recovery.Plane.Footprint.J μ (closure Y)ᶜ)

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {b : ℕ → Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {F : ℕ → Config → Field 2}
    {D : ℕ → MeasurableSpace Config} {J : Set.Iic (inferInstance : MeasurableSpace (Field 2))}
    (r : Realization ρ b μ π G F)

private theorem cylinder
    (h : Transports ρ b μ π G D J.val) {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ tests μ) :
    Tendsto (fun n => (record ρ (pulled_le (r.mesh n) (h.le n))).starProjection
      (embed r.field x)) atTop
      (𝓝 (embed r.field ((record μ.toMeasure h.limit).starProjection x))) := by
  obtain ⟨X,hX,hx⟩ := hx
  let u (n : ℕ) := ((r.square hX).varying n).toLp _
  have hu (n) : ⇑(u n) =ᵐ[ρ] (X ∘ F n) ∘ π n := ((r.square hX).varying n).coeFn_toLp
  have hi n := hX.memLp_comp (XY.freeState (b n)).toMeasure (r.measurable n)
  have h₁ := (tendsto_iff hu (embedded r.field hx)).mpr (r.square hX)
  have h₂ := (tendsto_iff
    (fun n => project_sample (r.mesh n) (h.le n) (hu n) (hi n))
    (project_field r.field h.limit hx)).mpr (h.project (hX.memLp _) hi (r.square hX))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with n hn hk
  let Q := record ρ (pulled_le (r.mesh n) (h.le n))
  have he := projection_dist_le Q (embed r.field x) (u n)
  rw [dist_comm (embed r.field x)] at he
  exact (dist_triangle (Q.starProjection (embed r.field x)) (Q.starProjection (u n)) (embed r.field ((record μ.toMeasure h.limit).starProjection x))).trans_lt
    ((add_lt_add (he.trans_lt hn) hk).trans_eq (add_halves ε))

theorem germ_limit
    (h : Transports ρ b μ π G D J.val) :
    GermLimit (embed r.field) (record μ.toMeasure h.limit)
      (fun n => record ρ (pulled_le (r.mesh n) (h.le n))) := by
  intro u x hu
  exact projection_tendsto_of_dense (total μ)
    (fun _ hx => cylinder (J := J) r h hx) hu

theorem transports (hd : ∀ n, D n ≤ (inferInstance : MeasurableSpace Config))
    (hl : GermLimit (embed r.field) (record μ.toMeasure J.property)
      (fun n => record ρ (pulled_le (r.mesh n) (hd n)))) :
    Transports ρ b μ π G D J.val := by
  refine ⟨hd,J.property,?_⟩
  intro X Z hX hZ hx
  let u n := (hx.varying n).toLp _
  have hu n : ⇑(u n) =ᵐ[ρ] Z n ∘ π n := (hx.varying n).coeFn_toLp
  have ht := (tendsto_iff hu (embedded r.field hX.coeFn_toLp)).mpr hx
  exact (tendsto_iff
    (fun n => project_sample (r.mesh n) (hd n) (hu n) (hZ n))
    (project_field r.field J.property hX.coeFn_toLp)).mp (hl ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
