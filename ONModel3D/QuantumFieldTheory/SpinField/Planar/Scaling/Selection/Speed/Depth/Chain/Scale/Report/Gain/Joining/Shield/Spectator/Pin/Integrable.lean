module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Limit

/-! Retain absolute integrability of the mixed marked coefficient when grouping the polynomial blocks of a passive word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

open Stress.Fixed.Construction (dist_position_le)
open Letter.Period.Magnetic.Packing (distance nearest_le nearest_le_one nearest_link)
open Collision (cell rounded_dist)
variable {x : Config 2 n} {e : ℝ}

open Network.Eliminate.Origin.Cap.Traction.Window (wordAt)
variable {hν : IsFreeBoundaryState betaChi ν} {U : Set (Point 2)} {X Z : Observable}
    {M K : ℝ} {l : Fin n → Fin 2}

open Letter.Period.Magnetic.Packing (cube cube_nearest measurable_distance)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped ENNReal

open Network.Mobius.Table (Mesh Clean clean_monic monic clean_mul sample_mul sample_limit)
open Network.Eliminate.Origin.Cap.Traction.Window (grid weight weight_continuous weight_support
  weight_compact corner corner_near block_integral)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window (integrate density)
variable {m : Mesh ν S p Q 1} {T : Network.Mobius.Table} {β : Block}


include m in
theorem mixed_integrable (hS : IsRawField S) (hp : p ≠ 0) (hu : T ∈ Clean U)
    (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O) (hM : 0 ≤ M)
    (h : Free.Replaced hν S p Q T U M) (hb : β.compact)
    (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    Integrable (density β (fun t => Network.Mobius.Table.value (normalizedKernel Q) (T * t))) := by
  obtain ⟨B,hB,hd⟩ := domination (m := m) he he' ho hM h hb hx
  have hl : ∀ᵐ y, Tendsto (fun j => spots hν m T β j y) atTop
      (𝓝 (density β (fun t => Network.Mobius.Table.value (normalizedKernel Q) (T * t)) y)) :=
    (ae_injective_config β.n).mono fun _ hy =>
      point_limit hS hp hu (ho.disjoint he.le) hb hx hy
  refine hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (spots_measurable _).aestronglyMeasurable) hl) ?_
  obtain ⟨j,hj⟩ := eventually_atTop.mp hd
  have hu' : ∀ᵐ y, ∀ n, j ≤ n → ‖spots hν m T β n y‖ ≤ B y :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => hj n hn
  filter_upwards [hl,hu'] with y hy hb
  exact le_of_tendsto hy.norm (eventually_atTop.mpr ⟨j,hb⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
