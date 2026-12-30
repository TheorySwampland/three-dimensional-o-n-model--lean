module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Scale
import Mathlib.Tactic.Linarith

/-! Exterior readings of the limiting stress tensor are approximated by
ordered lattice probes with one common budget for all lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)

variable {u : Slots} {B M κ δ ρ t e : ℝ} {b : Block}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}


variable {ι : Type} [Fintype ι] {D : Planar.Stress.Multiple.Expansion.Window.Table ι}

theorem reading_limit (S : Scene hν s T W κ M δ m X U K Λ)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u) (hD : D.compact) (hd : Separate D)
    (hout : ∀ j k y, y ∈ tsupport ⇑((D.term j).f k) → ρ*R/2 < radius y) :
    Tendsto (fun e => atScale Λ Δ W R u ρ t e D) (𝓝[>] 0) (𝓝 (reading Λ Δ W D R u ρ t)) := by
  have ht (j) := (localValue_limit S hr hu (hD j) (separate_free hd hD j S.size hρ (hout j))).const_mul
    (D.coeff j)
  exact tendsto_finsetSum Finset.univ fun j _ => ht j

theorem samples (S : Scene hν s T W κ M δ m X U K Λ) (hU : (U : Filter ℕ) ≤ atTop)
    (hA : 0 ≤ A) (hX : Input m X A) (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u)
    (hD : D.compact) (hd : Separate D)
    (hout : ∀ j k y, y ∈ tsupport ⇑((D.term j).f k) → ρ*R/2 < radius y) :
    Samples ν F (axialUnit hν) m.spacing m.radius X D u (budget M)
      (reading Λ Δ W D R u ρ t) := by
  intro ε hε
  obtain ⟨e,⟨he,hl⟩,hne⟩ :=
    ((atScale_limit S hU hA hX hρ hr hu hD hd hout).and
      (Metric.tendsto_nhds.mp (reading_limit S hρ hr hu hD hd hout) _ (half_pos hε))).exists
  refine (Eventually.frequently ?_ : ∃ᶠ i in (U : Filter ℕ), _).filter_mono hU
  filter_upwards [hU he, Metric.tendsto_nhds.mp hl _ (half_pos hε)] with i hi hclose
  obtain ⟨w,hfit,hprice,hval⟩ := hi
  refine ⟨w,fun j => ?_,hprice,?_⟩
  · exact (hfit j).trans (Critical.Cut.box_subset (by omega))
  · rw [hval, ← Real.dist_eq]
    rw [dist_comm] at hclose
    exact (dist_triangle_left _ _ (atScale Λ Δ W R u ρ t e D)).trans
      ((add_le_add hne.le hclose.le).trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
