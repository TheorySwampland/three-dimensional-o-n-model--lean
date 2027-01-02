module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Mass

/-! Sum one scalar limit per cell, keeping the original numbering and the
actual local integration chart. Normalize the auxiliary dual on the
whole sphere if no smaller set is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {I : Type} [Fintype I]

open Letter.Period.Magnetic.Insertion.Weak (Approach)
open Spherical.Atlas (openDomain change chart_change)
open Spherical.Mixed (scale)
open Module

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f : Atlas.Space → ℕ → Vector → J} {x : J}
    {z : Atlas.Space} {p : I → Atlas.Space}
    {w : I → Atlas.Space → ℝ} {s : I → Set Atlas.Space}


variable {n : ℕ}
    {y : Fin (Atlas.count n) → Atlas.Space}
    {a : Fin (Atlas.count n) → Atlas.Space → ℝ}
    {u : Fin (Atlas.count n) → Set Atlas.Space}

theorem whole_mass {z : Atlas.Space} (hz : ‖z‖ = 1) :
    0 < Atlas.area.real Set.univ :=
  mass_pos (x := 0) hz isOpen_univ (Set.mem_univ _)

theorem weighted_sum (μ : Dual ℝ J) {T : ℝ} (v : Atlas.Cell n → ℝ)
    (h : Tendsto (weighted a y f μ) atTop (𝓝 T))
    (hp : ∀ i, Tendsto (fun j => ∫ z, a i (Atlas.chart (y i) z) * μ (f (y i) j z))
      atTop (𝓝 (v (Atlas.number n i)))) :
    ∑ p, v p = T := by
  rw [← Equiv.sum_comp (Atlas.number n) v]
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hp i) h

theorem divided_sum (μ : Dual ℝ J) {T : ℝ} (v : Atlas.Cell n → ℝ)
    (h : Tendsto (divided u y f μ) atTop (𝓝 T))
    (hp : ∀ i, Tendsto (fun j => ∫ z in Atlas.chart (y i) ⁻¹' u i, μ (f (y i) j z))
      atTop (𝓝 (v (Atlas.number n i)))) :
    ∑ p, v p = T := by
  rw [← Equiv.sum_comp (Atlas.number n) v]
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hp i) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
