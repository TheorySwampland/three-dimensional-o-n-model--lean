module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Radius

/-! Erase the buffered seams at fixed outer radius, then
send that radius to infinity keeping the inner rectangle fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery Recovery.Plane
open Recovery.Plane.Hole
open Recovery.Plane.Hole.Reduce (view window_band finite_window center base_eq window_bound
  radius_tendsto exterior_disjoint flat_center)
open Recovery.Plane.Footprint (planeLift)
open StatisticalMechanics
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (heat : Reheat.Realization S b a z μ)
    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    {h : Lp ℝ 2 μ.toMeasure}
    (hB : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v))
      2 μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hS heat hre him hB hb

variable (hc : Guard.Corner) {δ : ℝ} (hδ : 0 < δ)

include hu hc

include hδ in
/-- Delete the two thin horizontal seams on the original coupling,
holding the outer frame fixed. -/
theorem seams (ht : Guard.Thin) {M : ℝ} (hM : 0 ≤ M) (hbot : -(M-1) < u.im-δ) (htop : v.im+δ < M-1)
    (hs : ∀ᶠ w : ℝ in 𝓝[>] 0,
      ∃ y : ℕ → Lp ℝ 2 ρ,
        (∀ i, y i ∈ view (r.mesh i) (Seam.lattice a u v δ M w i)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ view (r.mesh i) (Seam.Geometry.base (a i) u v δ M)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨n,hn'⟩ := (Local.width_tendsto.eventually_le_const (half_pos hδ)).exists
  refine step r hS heat hre him hB hb hu n _ ?_
  intro ε hε
  obtain ⟨w,hw,hgap⟩ :=
    (hs.and (Opening.Removal.remove hc ht heat.fine heat.mass him hδ hM hbot htop hε)).exists
  refine ⟨Seam.lattice a u v δ M w,hw,?_⟩
  filter_upwards [hgap.filter_mono hu] with i hi F hF hd
  apply hi (finite_window (a i) u v n).toFinset F hF
  · simpa only [Set.Finite.coe_toFinset] using hd
  · exact fun x hx => window_band hn' (by simpa only [Set.Finite.mem_toFinset] using hx)

/-- Remove the remaining unbounded exterior record. The radius is
chosen after fixing a physical neighborhood for the local test. -/
theorem far
    (hs : ∀ᶠ M : ℝ in atTop,
      ∃ y : ℕ → Lp ℝ 2 ρ,
        (∀ i, y i ∈ view (r.mesh i) (Seam.Geometry.base (a i) u v δ M)) ∧
        Tendsto y U (𝓝 (Transport.embed r.field h))) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ view (r.mesh i) (center (a i) u v δ)) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  obtain ⟨N,hN,hbox⟩ := window_bound heat.fine u v 0
  refine step r hS heat hre him hB hb hu 0 _ ?_
  intro ε hε
  obtain ⟨m,_,hgap⟩ := Opening.Remote.eventually_prediction hc
    (radius_tendsto heat.fine) (Opening.Exterior.Remote.radius_mass heat.mass) hN hε
  obtain ⟨M,hM,hA⟩ := ((eventually_ge_atTop ((m:ℝ)+1)).and hs).exists
  refine ⟨fun i => Seam.Geometry.base (a i) u v δ M,hA,?_⟩
  filter_upwards [hbox.filter_mono hu,hgap.filter_mono hu]
    with i hi hεi F hF hd
  have hdep : DependsOn F ((finite_window (a i) u v 0).toFinset : Set Site) := by
    simpa only [Set.Finite.coe_toFinset] using hd
  have hgap' := hεi 0 _ _ _ (flat_center (a i) u v δ) hi
    (exterior_disjoint (a i) m hM) F hF hdep
  rw [Set.Finite.coe_toFinset] at hgap'
  rw [base_eq]
  exact hgap'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal
end
