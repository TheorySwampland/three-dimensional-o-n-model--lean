module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.ApproxPhysical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Supply
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
import Mathlib.Tactic.NormNum

/-! On each visited primary law the calibrated disk and the unmarked
charge use the same physical realization and integer radii. This
gives the uniform filter package on compact sets of primary laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le Hilbert)
open Axis.Purity (frame)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior.Shell (Contours)
open Thermal.Exclusion.Detection.Physical.Calibration (Supply)
open Selection.Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {U : Ultrafilter ℕ} {R s : ℕ → ℝ} {a d e A b : ℝ}


open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Window (budget budget_pos)
open Thermal.Exclusion.Detection.Physical.Calibration (supply)
local notation "Ξ" => Planar.Recovery.Block.Coupling.Space


/-- Only the unmarked stress identity on the annular core remains
to be provided on each realization. -/
def Grid.AnnularInput (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (μ : FieldLaw 2) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (π : ℕ → Ξ → Config) (X : Ξ → Field 2)
    (r : Realization ρ ν.toMeasure μ π X
      fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (spacing (t n)))
    (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
    (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop),
    let ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    let he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
    let H := Hilbert hν (nested_le U hW) (ht.mono_left hu)
    ∀ (d : Mesh.Surface r hν hS ha hl hn hu hW ht he)
      (I : Submodule ℂ H) (hI : IsClosed (I : Set H)) (N : ℕ → ℕ),
      (∀ n, 0 < N n) → ∀ hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1),
      let g : Grid hν U t := ⟨S,p,μ,spacing ∘ t,hS,hp,ha,hl,he,ht,hu⟩
      ∀ K : Column g, Critical.Interaction.Conformal (Equator.Magnetic.kernel μ) K.Δ →
        Radial.Forecast.LocalCharge g r hn hW d I hI hN K

set_option maxHeartbeats 1200000 in
theorem Grid.input_of_annular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ primaryLaws ν S p)
    (h : Grid.AnnularInput hν hS hp μ) : Grid.Input hν hS p μ := by
  intro t ht hl hn ρ hρ π X r U hu W hW ha he H d I hI N hpos _ hN
  refine ⟨supply hν hS ha hl hn hu hW ht he hN hpos,?_⟩
  let g : Grid hν U t := ⟨S,p,μ,spacing ∘ t,hS,hp,ha,hl,he,ht,hu⟩
  obtain ⟨Δ,hs,hc⟩ := hμ.2
  obtain ⟨K⟩ := Column.of_scales g hs (Interior.system hν hS hp hμ.1 hs hc)
  have hk : K.Δ = Δ := (Equator.Law.dimension_eq hν hS hp hμ.1 K.scales).symm.trans
    (Equator.Law.dimension_eq hν hS hp hμ.1 hs)
  have hz : Radial.Forecast.LocalCharge g r hn hW d I hI hN K := @h t ht hl hn ρ hρ π X r U hu W hW d I hI N hpos hN K (by rwa [hk])
  have hw := Radial.Forecast.charged_of_local g r hn hW d I hI hN K hz
  refine ⟨budget K.M,(budget_pos K.templates.size.2.2.1).le,?_⟩
  filter_upwards [Radial.Forecast.admissible] with k hk
  exact Radial.Forecast.contours_at g r hn hW d I hI hN K hk.1 hk.2 hw

theorem filters_of_annular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {F : Set (FieldLaw 2)} (hc : IsCompact F) (hF : F ⊆ primaryLaws ν S p)
    (h : ∀ μ ∈ F, Grid.AnnularInput hν hS hp μ) :
    Available ν S p F 4 :=
  filters_of_grid hν hS hp hc hF (by norm_num) fun μ hm =>
    Grid.input_of_annular hν hS hp (hF hm) (h μ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
