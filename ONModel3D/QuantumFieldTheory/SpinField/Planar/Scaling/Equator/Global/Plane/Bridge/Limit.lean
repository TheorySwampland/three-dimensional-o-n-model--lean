module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Lower

/-! # Entrywise convergence by fixing the exterior only in the upper estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem weight_limit (hν : IsFreeBoundaryState betaChi ν) (x : Row s) (z : Row t) :
    Tendsto (fun n => (data (sample n)).toMeasure.real (cylinder x ∩ cylinder z)) atTop
      (𝓝 ((data ν).toMeasure.real (cylinder x ∩ cylinder z))) := by
  have he : MeasurableSet[observed 2 (↑(area s ∪ area t) : Set Site)] (hit x ∩ hit z) := by
    refine ⟨(measurable_hit x).inter (measurable_hit z),fun σ τ h => ?_⟩
    exact and_congr (agree (fun _ hi => h _ (Finset.mem_union_left _ hi)) x)
      (agree (fun _ hi => h _ (Finset.mem_union_right _ hi)) z)
  have hc : Continuous (fun _ : Config => (1:ℝ)) := continuous_const
  simpa only [entry,setIntegral_const,smul_eq_mul,mul_one] using
    event_limit (D := area s ∪ area t) hν he hc

theorem reduction_limit (hν : IsFreeBoundaryState betaChi ν) (x y : Row s) (t : Finset Bit) :
    Tendsto (fun n => reduction (data (sample n)) s t x y) atTop
      (𝓝 (reduction (data ν) s t x y)) := by
  simp only [reduction_apply]
  exact tendsto_finsetSum _ fun z _ => (weight_limit hν x z).sqrt.mul (weight_limit hν y z).sqrt

theorem discard (ν : ProbabilityMeasure Config) (x y : Row s) (t : Finset Bit) :
    localState (data ν) s x y ≤ reduction (data ν) s (t \ s) x y :=
  ciInf_le (f := fun u : Finset Bit => reduction (data ν) s (u \ s) x y)
    ⟨0,by rintro _ ⟨u,rfl⟩; exact reduction_nonneg ..⟩ t

theorem entry_limit (hν : IsFreeBoundaryState betaChi ν) (x y : Row s) :
    Tendsto (fun n => localState (data (sample n)) s x y) atTop
      (𝓝 (localState (data ν) s x y)) := by
  obtain ⟨F,hc,hd,hp,hw⟩ := ratio x y
  rw [tendsto_order]
  constructor
  · intro a ha
    rw [matrix_entry hν hc hd hp hw] at ha
    filter_upwards [(tendsto_order.mp (local_limit hν x hc)).1 a ha,lower_entry hc hd hw]
      with n hn hb
    exact hn.trans_le hb
  intro b hb
  obtain ⟨t,ht⟩ := ((tendsto_reduction_apply (data ν) x y).eventually_lt_const hb).exists
  exact ((reduction_limit hν x y (t \ s)).eventually_lt_const ht).mono fun n hn =>
    (discard (sample n) x y t).trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
