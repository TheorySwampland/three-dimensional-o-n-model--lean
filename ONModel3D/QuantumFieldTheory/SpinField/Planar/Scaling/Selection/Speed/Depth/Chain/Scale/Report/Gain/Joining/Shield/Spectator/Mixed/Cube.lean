module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Physical
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-! Transfer the summable product of inverse nearest distances from the unit cube to every fixed compact cube. -/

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

theorem majorant_measurable (n : ℕ) : Measurable (majorant (n := n)) :=
  Finset.measurable_prod _ fun i _ => (measurable_distance i).inv

theorem majorant_nonnegative (x : Config 2 n) : 0 ≤ majorant x :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.mpr
    (Letter.Period.Magnetic.Packing.nearest_nonneg _ _ _ (fun _ _ => dist_nonneg))

def blockCube (n : ℕ) := Set.univ.pi (fun _ : Fin n => closedBall (0 : Point 2) (1/2))

theorem majorant_integrable (n : ℕ) :
    Integrable ((blockCube n).indicator majorant) volume := by
  have hset : MeasurableSet (blockCube n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  refine IntegrableOn.integrable_indicator ?_ hset
  have he : (volume : Measure (Config 2 n)).restrict (blockCube n) =
      Measure.pi (fun _ : Fin n => cube) :=
    Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2)))
      (fun _ => closedBall 0 (1/2))
  rw [IntegrableOn,he]
  refine ⟨(majorant_measurable n).aestronglyMeasurable,?_⟩
  have h := cube_nearest zero_le_one (by norm_num) n
  change (∫⁻ x : Config 2 n, ‖majorant x‖ₑ ∂Measure.pi (fun _ => cube)) < ∞
  simp only [Real.eNorm_eq_ofReal (majorant_nonnegative _)]
  simpa only [majorant,Real.rpow_neg_one] using h.trans_lt ENNReal.ofReal_lt_top

theorem majorant_scale (ht : 0 < e) (ht' : e ≤ 1)
    (hx : Function.Injective x) : majorant x ≤ majorant (e • x) := by
  have hne : Function.Injective (e • x) :=
    (smul_right_injective _ ht.ne').comp hx
  refine Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (nearest_pos hx i)).le) fun i _ =>
    (inv_le_inv₀ (nearest_pos hx i) (nearest_pos hne i)).mpr ?_
  · unfold Letter.Period.Magnetic.Packing.distance
    rcases nearest_link (fun j l => dist (x j) (x l)) Finset.univ i with h|⟨j,hj,hji,h⟩
    · rw [h]
      exact nearest_le_one ..
    rw [h]
    refine le_trans (nearest_le _ _ _ hj hji) ?_
    rw [Pi.smul_apply,Pi.smul_apply,dist_eq_norm,← smul_sub,norm_smul_of_nonneg ht.le,
      ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg ht'

theorem majorant_compact {B : ℝ} (hB : 1 ≤ B) :
    Integrable ((closedBall (0 : Config 2 n) B).indicator majorant) volume := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hb := zero_lt_one.trans_le hB
  let t := (2*B)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hB])
  refine ((majorant_integrable n).comp_smul ht.ne').mono'
    ((majorant_measurable n).indicator measurableSet_closedBall).aestronglyMeasurable ?_
  filter_upwards [ae_injective_config n] with x hx
  by_cases hs : x ∈ closedBall (0 : Config 2 n) B
  · have hu : t • x ∈ blockCube n := by
      intro i _
      rw [mem_closedBall_zero_iff,Pi.smul_apply,norm_smul_of_nonneg ht.le]
      have hn := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hs)
      unfold t
      rw [inv_mul_le_iff₀ (show 0 < 2*B by positivity)]
      linarith only [hn]
    rw [Set.indicator_of_mem hs,Set.indicator_of_mem hu,Real.norm_of_nonneg (majorant_nonnegative x)]
    exact majorant_scale ht ht' hx
  rw [Set.indicator_of_notMem hs,norm_zero]
  exact Set.indicator_nonneg (fun y _ => majorant_nonnegative y) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
