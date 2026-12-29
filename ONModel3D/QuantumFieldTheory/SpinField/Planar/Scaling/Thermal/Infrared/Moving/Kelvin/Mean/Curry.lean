module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Limit

/-! The vacuum limit is the same on every sufficiently late layer.
The layer and the mesh need not be coupled by a diagonal sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Probe Angle mean scalar gap)
open Angular.Response (domain cost major)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {D : Set (Point 2)} {α C B Δ : ℝ} {a b : Spacing} {ν π : Bond.State}
    {ξ : Probe}

open Angular.Response (moment)
open Dose.Neutral.Dipole (vacuum)
variable {K : Critical.Interaction.Kernel 2}

theorem strong_curry {v : ℕ × ℕ → Bond.State} {r c : ℕ × ℕ → Spacing} {p : Filter ℕ}
    (hp : p ≤ atTop) (h : Dose.Leg.Geometry K Δ)
    (hl : 0 < α) (hu : α < 3/2) (hC : 0 ≤ C)
    (hs : ∀ᶠ j in atTop, ∀ᶠ i in atTop, Length.Return.Active (v (j,i)) ∧
      Scaled (v (j,i)) α C (r (j,i)) (c (j,i)))
    (hD : IsCompact D) (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1)
    (q : Fin n → Bool) (hr : ∀ᶠ j in atTop,
      Reads atTop (fun i => v (j,i)) (fun i => r (j,i)) (fun i => c (j,i)) K Δ q) :
    Response.Strong (atTop.curry p) D (interior D)
      (fun i z => mean (v i) (Response.mark Δ unit (r i) (c i) q z))
      (moment (vacuum K Δ) q) := by
  have he := (hs.and hr).mono fun j hj =>
    strong (v := fun i => v (j,i)) (r := fun i => r (j,i)) (c := fun i => c (j,i))
      h hl hu hC hj.1 hD hd q hj.2
  refine ⟨moment_continuous h hd _ q,he.exists.choose_spec.mem,?_,?_⟩
  · exact eventually_curry_iff.mpr (he.mono fun _ hj => hj.eventual.filter_mono hp)
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  exact he.mono fun _ hj => (Metric.tendsto_nhds.mp hj.limit ε hε).filter_mono hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
