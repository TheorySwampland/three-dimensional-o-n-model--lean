module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Region
public import UniqueCFT.Entropy.MatrixContinuity
import Mathlib.Tactic.Linarith

/-! The local matrix elements and full record converge before the next row is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open CenterPlane
open UniqueCFT.Entropy
open Equator.Plane (Bit data layer block)
open Equator.Plane.Bridge (Config Row hit area observed_hit measurable_hit agree entry pair
  continuous_pair decompose)
open Stiffness.Markov (level lower upper given mirror reindex)
open scoped Topology

open Equator.Plane.Bridge (discard)

variable (β : Length.Band) {s t : Finset Bit}
local notation "rowLaw" => (XY.freeState β)

theorem joint_weight_limit (x : Row s) (z : Row t) :
    Tendsto (fun n => (data (sample β n)).toMeasure.real (cylinder x ∩ cylinder z)) atTop
      (𝓝 ((data rowLaw).toMeasure.real (cylinder x ∩ cylinder z))) := by
  have he : MeasurableSet[observed 2 (↑(area s ∪ area t) : Set Site)] (hit x ∩ hit z) := by
    refine ⟨(measurable_hit x).inter (measurable_hit z),fun σ τ h => ?_⟩
    exact and_congr (agree (fun _ hi => h _ (Finset.mem_union_left _ hi)) x)
      (agree (fun _ hi => h _ (Finset.mem_union_right _ hi)) z)
  have hc : Continuous (fun _ : Config => (1:ℝ)) := continuous_const
  simpa only [entry,setIntegral_const,smul_eq_mul,mul_one] using
    Surface.Plane.event_limit β (D := area s ∪ area t) he hc

theorem reduction_limit (x y : Row s) (t : Finset Bit) :
    Tendsto (fun n => reduction (data (sample β n)) s t x y) atTop
      (𝓝 (reduction (data rowLaw) s t x y)) := by
  simp only [reduction_apply]
  exact tendsto_finsetSum _ fun z _ => (joint_weight_limit β x z).sqrt.mul (joint_weight_limit β y z).sqrt

theorem entry_limit (x y : Row s) :
    Tendsto (fun n => localState (data (sample β n)) s x y) atTop
      (𝓝 (localState (data rowLaw) s x y)) := by
  obtain ⟨F,hc,hd,hp,hw⟩ := ratio β x y
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [matrix_entry β hc hd hp hw] at ha
    have ht := Surface.Plane.event_limit β (D := area s) (E := hit x)
      ⟨measurable_hit x,fun _ _ h => agree h x⟩ hc
    filter_upwards [(tendsto_order.mp ht).1 a ha,lower_entry β hc hd hw]
      with n hn hb
    exact hn.trans_le hb
  intro b hb
  obtain ⟨t,ht⟩ := ((tendsto_reduction_apply (data rowLaw) x y).eventually_lt_const hb).exists
  exact ((reduction_limit β x y (t \ s)).eventually_lt_const ht).mono fun n hn =>
    (discard (sample β n) x y t).trans_lt hn

theorem state (s : Finset Bit) :
    Tendsto (fun n => localState (data (sample β n)) s) atTop (𝓝 (localState (data rowLaw) s)) :=
  tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => entry_limit β x y

theorem finite (s : Finset Bit) :
    Tendsto (fun n => regionEntropy (data (sample β n)) s) atTop
      (𝓝 (regionEntropy (data rowLaw) s)) :=
  tendsto_entropy (state β s) (.of_forall fun _ => (localState_posSemidef ..).isHermitian)
    (localState_posSemidef ..).isHermitian

theorem empty_limit (A : Finset Sweep.Site) :
    Tendsto (fun n => record β n ∅ A) atTop (𝓝 (Equator.Plane.entropy rowLaw A)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := ((Equator.Plane.Tail.small β.val A).eventually_lt_const he).exists
  have hq := ((Equator.Plane.Tail.free (XY.freeState_free (Surface.Plane.positive β).le)).error A k).trans_lt hk
  filter_upwards [Equator.Plane.Limit.eventually_layer A,
    (Metric.tendsto_nhds.mp (finite β (block k A)) _ he)] with n hn hn'
  have hs := (truncation β n hn k).trans_lt hk
  rw [Real.dist_eq] at hn' ⊢
  rw [abs_sub_comm] at hq
  refine (abs_sub_le _ (regionEntropy (data (sample β n)) (block k A)) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (abs_sub_le _ (regionEntropy (data rowLaw) (block k A)) _)) ?_
  linarith only [hs,hq,hn']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge
end
