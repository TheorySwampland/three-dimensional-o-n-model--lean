module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Limit

/-! A compact magnetic block and its truncations are local tests on the same domain. Keep the second moment on the original mesh. -/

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

theorem block_info (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    Measurable[info O] β.value := by
  let : MeasurableSpace (Field 2) := info O
  exact Finset.measurable_prod _ fun j _ =>
    evaluate (β.tests_compact hb j) ((tsupport_comp_subset
      (g := fun x : ℝ => x • EuclideanSpace.single (β.l j) (1:ℝ)) (zero_smul _ _)
        (β.f j)).trans (hx j))

theorem clipped (hB : 0 < B) (hb : β.compact) (hx : ∀ i, tsupport ⇑(β.f i) ⊆ O) :
    (fun ω => clip B (β.value ω)) ∈ views O := by
  let : MeasurableSpace (Field 2) := info O
  have hc : Continuous β.value := continuous_finsetProd _ fun _ _ => continuous_eval_const _
  exact ⟨continuous_const.min (continuous_const.max hc),
    measurable_const.min (measurable_const.max (block_info hb hx)),B,
    fun ω => clip_bound hB.le (β.value ω)⟩

theorem squared (hS : IsRawField S) (hp : p ≠ 0) :
    Tendsto (fun j => ∫ σ, Network.Eliminate.Origin.Point.Trim.sample S (axialUnit hν) (m.spacing j) β σ ^ 2 ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, β.value ω ^ 2 ∂(normalizedLaw Q).toMeasure)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,m.vanishing,m.law⟩
  let b := β.join β
  have ht := Equator.Rigid.axialUnit_limit hν hS hp m.vanishing m.law (hg.unit hν hS hp hQ)
  have hh := (ht.2 b.n b.tests).2.2
  have he (j) : mixedMoment (law ν S (axialUnit hν) (m.spacing j)) b.tests =
      ∫ σ, Network.Eliminate.Origin.Point.Trim.sample S (axialUnit hν) (m.spacing j) β σ ^ 2 ∂ν.toMeasure := by
    rw [law,(lattice_scaled hS _).mixedMoment_map]
    exact integral_congr_ae (.of_forall fun σ =>
      (β.value_join β _).trans (pow_two _).symm)
  have hv : mixedMoment (normalizedLaw Q) b.tests =
      ∫ ω, β.value ω ^ 2 ∂(normalizedLaw Q).toMeasure :=
    integral_congr_ae (.of_forall fun ω => (β.value_join β ω).trans (pow_two _).symm)
  simp only [he,hv] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
