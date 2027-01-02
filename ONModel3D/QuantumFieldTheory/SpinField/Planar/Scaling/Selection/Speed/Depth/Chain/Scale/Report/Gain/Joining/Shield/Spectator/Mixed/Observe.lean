module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Choice

/-! Apply the exterior identity to a clipped block at each mesh, and compare it to the same unclipped polynomial before taking the limit. -/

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


open Stress.Fixed.Construction.Trim (clip clip_bound)
open Network.Eliminate.Origin.Point.Trim (sample sample_continuous)
open Recovery.Strong.Magnetic (evaluate info local_lattice)
open Zoom (project response bounded_project views)
variable {B : ℝ} {v : Field 2 → ℝ}

theorem clip_mesh (hS : IsRawField S) (ho : Disjoint U O) (hM : 0 ≤ M)
    (h : Spectator.Local ν (position a ⁻¹' U) X M)
    (hB : 0 < B) (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    B * |(∫ σ, X σ * Network.Eliminate.Origin.Point.Trim.sample S (axialUnit hν) a β σ ∂ν.toMeasure) -
      ∫ σ, X σ * project S (axialUnit hν) a (fun ω => clip B (β.value ω)) σ ∂ν.toMeasure| ≤
      M * ∫ σ, Network.Eliminate.Origin.Point.Trim.sample S (axialUnit hν) a β σ ^ 2 ∂ν.toMeasure := by
  obtain ⟨Z,hZ,hz⟩ := h
  let t := Network.Eliminate.Origin.Point.Trim.sample S (axialUnit hν) a β
  have ht : IsBoundedObservable t :=
    .of_continuous (sample_continuous hS _ hb)
  have hg := clipped hB hb hx
  have hl := bounded_project hS (axialUnit hν) a hg
  have he : Recovery.location a ⁻¹' O ⊆ (position a ⁻¹' U)ᶜ :=
    fun _ h₁ h₂ => Set.disjoint_left.mp ho h₂ h₁
  rw [hZ.equal _ ht ((local_lattice hS (axialUnit hν) a (block_info hb hx)).mono he),
    hZ.equal _ hl ((local_lattice hS (axialUnit hν) a hg.2.1).mono he)]
  refine clip_integral (X := Z) (Y := t) hB hM hz
    ((hZ.right.mul ht).integrable _) ((hZ.right.mul hl).integrable _) ?_
  simpa only [pow_two] using (ht.mul ht).integrable ν

theorem observed (hS : IsRawField S) (hp : p ≠ 0) (hu : T ∈ Clean U)
    (he : 0 < e) (he' : e ≤ 1/16) (ho : Away e U O) (hM : 0 ≤ M)
    (h : Free.Replaced hν S p Q T U M)
    (hv : Free.Probed hν m O T v)
    (hB : 0 < B) (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    B * |integrate β (fun t => Network.Mobius.Table.value (normalizedKernel Q) (T * t)) -
      ∫ ω, clip B (β.value ω) * v ω ∂(normalizedLaw Q).toMeasure| ≤
      M * ∫ ω, β.value ω ^ 2 ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨W,hW,hv'⟩ := hv
  have hr := (integral_limit (m := m) hS hp hu he he' ho hM h hb hx).mono_left hW
  have ht := hv' _ (clipped hB hb hx)
  refine le_of_tendsto_of_tendsto ((hr.sub ht).abs.const_mul B)
    (((squared (β := β) (m := m) (hν := hν) hS hp).mono_left hW).const_mul M) ?_
  filter_upwards [hW (h (Free.rounded m))] with j hj
  exact clip_mesh (hν := hν) hS (ho.disjoint he.le) hM hj hB hb hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
