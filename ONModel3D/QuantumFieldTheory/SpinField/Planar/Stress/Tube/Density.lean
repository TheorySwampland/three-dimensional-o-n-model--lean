module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Express a soft cross response in terms of the excess joint density of
two aligned pins, in the original finite-volume measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open NonGaussian.Threshold (betaChi_pos)

theorem cross_lower {Ω S T : Finset Site} {C : ℝ} (hd : Disjoint S T)
    (h : UniformCross Ω S T C) (t : ℝ) (ht : 0 < t) :
    let W := graphWeight (start Ω) (stop Ω) (fun _ => betaChi)
    let P := marginal (region Ω S) W 1 * marginal (region Ω T) W 1
    let q := latticeCross Ω (supported Ω S t) (supported Ω T t)
    q * P ≤ (2 + q) * (marginal (region Ω (S ∪ T)) W 1 - P) := by
  have hJ : 0 ≤ (fun _ : ↥(XY.Current.internalBonds Ω) => betaChi) :=
    fun _ => betaChi_pos.le
  have hu (s : ℝ) (hs : 0 < s) :
      cross (start Ω) (stop Ω) (fun _ => betaChi)
        (pinField (region Ω S) s) (pinField (region Ω T) s) ≤ C := by
    rw [pinField_region, pinField_region]
    exact h s hs
  have hd' := region_disjoint (Ω := Ω) hd
  obtain ⟨K, _, hK, hle⟩ := Hole.pin_profile hJ hd' hu
  have hn := Hole.pin_cross_mono (x := start Ω) (y := stop Ω) hJ hd' (s := 0) le_rfl ht.le
  simp only [pinField_region] at hn hle
  have hq : 0 ≤ latticeCross Ω (supported Ω S t) (supported Ω T t) := by
    refine le_trans ?_ hn
    simp [cross, supported]
  rw [region_union]
  exact aligned_lower hd' hJ hK hq (hle t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
