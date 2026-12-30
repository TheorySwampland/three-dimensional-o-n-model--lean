module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! Predictions of one spin and of the difference of two spins from a distant shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far

section

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

/-- The first radius is four times the length of the displacement. -/
theorem shell (ht : Current.BoundedTwist) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
      ∀ H, Envelope β ν A H → ∀ r l : ℕ, 1 ≤ l → 32*l ≤ r → r ≤ H → ∀ u ∈ box l, ∀ j : Fin 2,
      prediction β (Far.field 0 j - Far.field u j) r ≤ B * unit ν r * ((l:ℝ)/r) := by
  obtain ⟨C,hC,htr⟩ := Detect.transfer ht (by norm_num : (0:ℝ) ≤ 3)
  have hz := slope_pos
  let B := C * (8*A + slope)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro β ν hν H h r l hl hrl hrH u hu j
  let s := 4*l
  have hs : 1 ≤ s := by unfold s; omega
  have hrs : 2*s ≤ r := by unfold s; omega
  have hls : 2*l ≤ s := by unfold s; omega
  have hsr : s ≤ r := by omega
  have hr : 1 ≤ r := by omega
  have hp : 0 < (r:ℝ) := by positivity
  have hn : 0 ≤ Far.price ν r := Far.price_nonneg ν r
  have hi : (s:ℝ)^3 * prediction β (Far.field 0 j - Far.field u j) s ≤
      8*A * l * Far.price ν r := by
    refine (mul_le_mul_of_nonneg_left (h.initial hs (hsr.trans hrH) hls hu j)
      (by positivity : 0 ≤ (s:ℝ)^3)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_mono hν hsr) (by positivity))
    rw [price_eq ν hs]
    unfold s
    push_cast
    exact le_of_eq (by ring)
  have hm (t : ℕ) (hts : 2*s ≤ t) (htr : t ≤ r) :
      (t:ℝ)^(3:ℝ) * Shell.mirror ν (Far.field 0 j - Far.field u j) t ≤ slope * l * Far.price ν r := by
    rw [Real.rpow_ofNat]
    exact difference_mirror hν hu (by unfold s at hts; omega) (by omega) htr j
  have ht' := htr β ν hν s r _ _ hs hrs ((continuous_field 0 j).sub (continuous_field u j))
    (depends_sub j (Cut.box_subset (by omega : l ≤ s) hu)) (by positivity) hm
  rw [Real.rpow_ofNat,Real.rpow_ofNat] at ht'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)^3)
  refine ht'.trans ((mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hC.le).trans_eq ?_)
  rw [price_eq ν hr]
  unfold B
  field_simp

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far
end
