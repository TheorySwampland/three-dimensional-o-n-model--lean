module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Place

/-! The full mixed Riemann sum converges on the original mesh. Only the limiting configuration needs to be injective. -/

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


theorem point_limit (hS : IsRawField S) (hp : p ≠ 0) (hu : T ∈ Clean U)
    (ho : Disjoint U O) (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O)
    {y : Config 2 β.n} (hy : Function.Injective y) :
    Tendsto (fun j => spots hν m T β j y) atTop
      (𝓝 (Network.Mobius.Table.value (normalizedKernel Q) (T * monic β.l y) * Network.Eliminate.Origin.Cap.Traction.Window.weight β y)) := by
  have hc : Tendsto (fun j => corner (m.spacing j) y) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => corner_near (m.spacing j) y) m.vanishing)
  by_cases hm : y ∈ tsupport (Network.Eliminate.Origin.Cap.Traction.Window.weight β)
  · have hv := clean_mul hu (clean_monic β.l hy
      (fun i => hx i (weight_support hb hm i))) ho
    have ht := sample_limit hν hS hp m.vanishing m.law hv
      (Network.Mobius.Table.tracks_cell m.vanishing _)
    refine (ht.mul (((weight_continuous β).tendsto _).comp hc)).congr fun j => ?_
    change (∫ σ, (Free.rounded m).read hν (T * monic β.l y) j σ ∂ν.toMeasure) *
        Network.Eliminate.Origin.Cap.Traction.Window.weight β (corner (m.spacing j) y) = _
    rw [mul_comm,spots,grid]
    refine congrArg (_ * ·) ?_
    have he : (Free.rounded m).read hν (T * monic β.l y) j =
        ((Free.rounded m).read hν T j) * ((Free.rounded m).read hν (monic β.l y) j) := sample_mul T _
    rw [he,Free.read_word]
    rfl
  rw [image_eq_zero_of_notMem_tsupport hm,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hm)] with j hj
  change 0 = Network.Eliminate.Origin.Cap.Traction.Window.weight β (corner (m.spacing j) y) * _
  rw [hj,Pi.zero_apply,zero_mul]

theorem integral_limit (hS : IsRawField S) (hp : p ≠ 0) (hu : T ∈ Clean U)
    (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O) (hM : 0 ≤ M)
    (h : Free.Replaced hν S p Q T U M) (hb : β.compact)
    (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    Tendsto (fun j => ∫ σ, (Free.rounded m).read hν T j σ * Network.Eliminate.Origin.Point.Trim.sample
      S (axialUnit hν) (m.spacing j) β σ ∂ν.toMeasure) atTop
      (𝓝 (integrate β (fun t => Network.Mobius.Table.value (normalizedKernel Q) (T * t)))) := by
  obtain ⟨B,hB,hd⟩ := domination (m := m) he he' ho hM h hb hx
  let f := fun y : Config 2 β.n =>
    Network.Mobius.Table.value (normalizedKernel Q) (T * monic β.l y) * Network.Eliminate.Origin.Cap.Traction.Window.weight β y
  have hh : Tendsto (fun j => ∫ y, spots hν m T β j y) atTop (𝓝 (∫ y, f y)) :=
    tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun _ => (spots_measurable _).aestronglyMeasurable)
      hd hB ((ae_injective_config β.n).mono fun _ hy => point_limit hS hp hu
        (ho.disjoint he.le) hb hx hy)
  exact hh.congr fun j => (block_integral hν hS hb _ (Network.Mobius.Table.sample_bounded
    _ _ T)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
