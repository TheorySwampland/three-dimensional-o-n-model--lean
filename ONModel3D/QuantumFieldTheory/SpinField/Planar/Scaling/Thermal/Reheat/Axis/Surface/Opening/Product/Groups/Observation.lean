module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Observation.Projection

/-! Recover a bounded reading with an extra mesh index by projecting
its magnetic limit onto each thermal observation. The limiting
vector belongs to every open enlargement of the common support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set Bornology
open Recovery.Plane.Hole.Reduce (view)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Plane.Footprint.Exterior.Grid (mem_sites)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open UniqueCFT.Entropy.Kosaki (projection_best)
open scoped RealInnerProductSpace
open scoped Topology

theorem observation_projection_tendsto {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n))) (A : ℕ → Set Site)
    {l : Filter ι} {j : ι → ℕ} {W : ι → SpinConfiguration 2 → ℝ} {C : ℝ}
    (hW : ∀ p, Measurable[Recovery.Cell.information (A (j p))] (W p))
    (hC : ∀ p σ, |W p σ| ≤ C) {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun p => ∫ ξ, (W p (π (j p) ξ) - x (g ξ))^2 ∂ρ) l (𝓝 0)) :
    Tendsto (fun n => (view (r.mesh n) (A n)).starProjection (embed r.field x))
      (Filter.map j l) (𝓝 (embed r.field x)) := by
  let X := embed r.field x
  let F (p : ι) := W p ∘ π (j p)
  have hFM (p : ι) : Measurable (F p) :=
    ((hW p).mono (Recovery.Cell.information_le _) le_rfl).comp (r.mesh (j p)).measurable
  have hF (p : ι) : MemLp (F p) 2 ρ :=
    MemLp.of_bound (hFM p).aestronglyMeasurable C (.of_forall fun ξ => by
      rw [Real.norm_eq_abs]
      exact hC p (π (j p) ξ))
  let y (p : ι) := (hF p).toLp (F p)
  have hy (p : ι) : y p ∈ view (r.mesh (j p)) (A (j p)) := by
    have hM : Measurable[(Recovery.Cell.information (A (j p))).comap (π (j p))] (F p) :=
      (hW p).comp (comap_measurable _)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hM.stronglyMeasurable.aestronglyMeasurable.congr (hF p).coeFn_toLp.symm)
  have hcoefX : ⇑X =ᵐ[ρ] x ∘ g := embedded r.field (EventuallyEq.rfl : ⇑x =ᵐ[μ.toMeasure] ⇑x)
  have hd (p : ι) : dist (y p) X ^ 2 = ∫ ξ, (F p ξ - x (g ξ))^2 ∂ρ := by
    exact Multiply.Scalar.dist_sq (hF p).coeFn_toLp hcoefX
  have ht : Tendsto (fun p => dist (y p) X ^ 2) l (𝓝 0) :=
    hx.congr fun p => (hd p).symm
  have hd0 : Tendsto (fun p => dist (y p) X) l (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using ht.sqrt
  refine tendsto_map' (tendsto_iff_dist_tendsto_zero.mpr ?_)
  exact squeeze_zero (fun _ => dist_nonneg) (fun p => projection_best X (hy p)) hd0

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))

omit [IsProbabilityMeasure ρ] in
/-- Strong convergence of the canonical projections gives membership in the limiting view. -/
theorem observations_of_projection {U : Ultrafilter ℕ} {A : ℕ → Set Site}
    {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun n => (view (r.mesh n) (A n)).starProjection (embed r.field x))
      U (𝓝 (embed r.field x))) :
    x ∈ Opening.Exterior.observations r U A := by
  let y (n : ℕ) := (view (r.mesh n) (A n)).starProjection (embed r.field x)
  refine ⟨y,‖embed r.field x‖,.of_forall fun n => (view (r.mesh n) (A n)).norm_starProjection_apply_le _,
    .of_forall fun n => (view (r.mesh n) (A n)).starProjection_apply_mem _,fun w => ?_⟩
  rw [← (embed r.field).inner_map_map w x]
  exact tendsto_const_nhds.inner hx

/-- A strong limit of bounded observations on a common physical support is magnetic
and lies in each separated open enlargement of that support. -/
theorem observation_support {ι : Type*}
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {ℱ : Ultrafilter ι} {j : ι → ℕ} (hℱ : Tendsto j ℱ atTop)
    {D : Set ℂ} (hD : IsBounded D) {W : ι → SpinConfiguration 2 → ℝ} {C : ℝ}
    (hW : ∀ p, Measurable[sampledInformation (a (j p)) D] (W p))
    (hC : ∀ p σ, |W p σ| ≤ C) {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun p => ∫ ξ, (W p (π (j p) ξ) - x (g ξ))^2 ∂ρ) ℱ (𝓝 0)) :
    x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure ∧
      ∀ E : Set ℂ, IsOpen E → closure D ⊆ E → x ∈ inside r E := by
  let U := ℱ.map j
  have hU : (U : Filter ℕ) ≤ atTop := hℱ
  let A (n : ℕ) := Recovery.Plane.Footprint.Exterior.Grid.sites (a n) D
  have hObs : x ∈ Opening.Exterior.observations r U A :=
    observations_of_projection r (observation_projection_tendsto r A hW hC hx)
  have hplane : ∀ᶠ n in U, ∀ x ∈ A n, x 0 = 0 :=
    .of_forall fun n x hx => (mem_sites.mp hx).1
  have hc := Guard.corner Planar.Current.bounded_twist
  have hf := Opening.plane r hS hR hc
  exact ⟨Opening.Exterior.plane r hf hU hplane hObs, fun E hE hDE =>
    Opening.Exterior.localize r hS hR hf hU hc (Guard.slit_of_twist Planar.Current.bounded_twist)
      hD hE hDE hObs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
