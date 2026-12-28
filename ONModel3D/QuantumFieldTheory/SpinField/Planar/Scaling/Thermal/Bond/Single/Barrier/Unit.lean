module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! The original probe unit works on every sufficiently fine mesh.
Only compactness and critical susceptibility growth enter here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open MeasureTheory NonGaussian Filter Critical Critical.Interaction
open Stress.Fixed.Construction.Displacement.Report
open Recovery.Block
open QFTInfra.Foundation (Point)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}

theorem units (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ a : Spacing in atBot,
      a.val ^ 3 * (probeUnit ν S f a).val ≤ A * Critical.amplitude ν (meshRadius a) ∧
      Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * (probeUnit ν S f a).val := by
  let hp := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  obtain ⟨L,U,hL,hU,ht⟩ := probe_comparable hν hS hf
  refine ⟨L⁻¹, U, inv_pos.mpr hL, hU, ?_⟩
  filter_upwards [ht, probe_pos hν hS hf] with a ha h
  have he : (probeUnit ν S f a).val = (probeNorm ν S f a)⁻¹ := by simp [probeUnit,h]
  have hm : (probeUnit ν S f a).val ≤ L⁻¹ * (varianceUnit ν hp a).val := by
    rw [he, le_inv_mul_iff₀ hL, ← div_eq_mul_inv, div_le_iff₀ h]
    exact ha.1
  have hn : (varianceUnit ν hp a).val ≤ U * (probeUnit ν S f a).val := by
    rw [he, ← div_eq_mul_inv, le_div_iff₀ h]
    exact ha.2
  rw [← cell_volume_mul_unit hp]
  have hw := (pow_pos a.property 3).le
  exact ⟨(mul_le_mul_of_nonneg_left hm hw).trans_eq (mul_left_comm ..),
    (mul_le_mul_of_nonneg_left hn hw).trans_eq
      ((mul_left_comm ..).trans (mul_assoc ..).symm)⟩

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    {D : Set (Point 2)} (hD : IsOpen D) :
    Smooth.Net D ν S (probeUnit ν S f) ∧ White.Price ν ∧ White.Weak ν ∧ White.Rows ν ∧
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ a : Spacing in atBot,
        Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * (probeUnit ν S f a).val := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hr : ∀ n, Charge.Regular (boxSum ν) (3/2+η) c⁻¹ n := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact hg.regular hc
  obtain ⟨A,B,hA,hB,ht⟩ := units hν hS hf
  have hL := inv_pos.mpr hc
  exact ⟨Smooth.net_of_bound hD hν hS (by linarith only [hη] : 1 ≤ 3/2+η)
    hL hr hA (ht.mono fun _ h => h.1), White.price hν hη hL hr,
    White.weak hν hη hL hr, White.rows_of_regular hν hη hL hr, B, hB, ht.mono fun _ h => h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
