module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Infinite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Volume

/-! Restrict the zero-extended retained graph to the punctured volume,
then exhaust the original free graphs. Only readings internal to the
retained volume are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open NonGaussian.Threshold (betaChi_pos)
open Ring.Lattice (retain retain_map graph coupling)
open Ring.Endpoint (angles spin continuous_spin)
open Single (mean)
open XY.Current (internalBonds)
variable {t L : ℕ} {Ω : Finset Site} {F : SpinConfiguration 2 → ℝ}

theorem mean_retained (ho : volume t L ⊆ Ω) (hf : Continuous F)
    (hd : DependsOn F (volume t L : Set Site)) :
    mean Ω (retained t L) F = ∫ σ, F σ ∂(punctured t (4 * L)).toMeasure := by
  let V := volume t L
  have hi : Ring.Lattice.band 0 1 ⊆ V := by
    intro x hx
    have hm := Ring.Lattice.mem_band.mp hx
    rw [show ((0 - 1 : ℕ) : ℝ) = 0 by norm_num,zero_mul,Nat.cast_one] at hm
    linarith only [hm.1,hm.2]
  have he : (retain V Ω 0 1 betaChi_pos.le).coupling =
      fun f => retained t L f.val := by
    funext f
    simp [retain, V, retained, coupling]
  have hw : mean Ω (retained t L) F =
      ∫ a, F (spin Ω a) ∂(angles (retain V Ω 0 1 betaChi_pos.le)).toMeasure := by
    rw [mean, Single.field, LayerBridge.Twist.graphWeight_eq, ← he]
    exact (FixedCenter.Four.Word.integral_law (retain V Ω 0 1 betaChi_pos.le).charge
      (retain V Ω 0 1 betaChi_pos.le).coupling (fun a => F (spin Ω a))).symm
  have hfree : (∫ σ, F σ ∂(punctured t (4 * L)).toMeasure) =
      ∫ σ, F σ ∂(region V 0 1 betaChi_pos.le).toMeasure := by
    rw [region_critical hi]
    exact Cover.free_eq hf.measurable hd
  have hspin : Continuous (fun z => F (spin V z)) := hf.comp (continuous_spin V)
  rw [hw,hfree,region_integral _ _ _ _ hf,← retain_map ho 0 1 betaChi_pos.le,
    integral_map (Finset.measurable_restrict₂ (X := fun _ => Circle) ho).aemeasurable
      hspin.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun a => hd ?_)
  intro x hx
  rw [spin,spin,fillRegion,fillRegion,dite_eq_left (ho hx),dite_eq_left (show x ∈ V from hx)]
  rfl

theorem tendsto_mean (hf : Continuous F) :
    Tendsto (fun Ω => mean Ω (fun _ => betaChi) F) atTop
      (𝓝 (∫ σ, F σ ∂Wall.vacuum)) := by
  have h := Single.tendsto_mean 0 1 betaChi_pos.le hf
  have he : coupling 0 1 betaChi = fun _ => betaChi := by
    funext f
    simp [coupling]
  rw [he, Ring.Lattice.state_critical] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
