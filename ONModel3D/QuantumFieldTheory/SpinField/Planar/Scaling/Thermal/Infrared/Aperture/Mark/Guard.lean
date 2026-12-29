module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.History
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Drop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One fixed enlargement of the clear cube protects both the positive
axis step and the full ring. The same axial drop pays the boundary loss
at either distance, for all temperatures in the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard

open NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Chain
open Bridge.Arm (retract retract_val)
open Bridge.Prediction (region region_mono)
open Critical
open StatisticalMechanics.PhaseDiagram
open Length (Band in_band)

def pad (i : ℕ) (z : Site) := z + Adaptive.axisStep i

theorem uniform : ∃ d : ℕ, 4 ≤ d ∧ ∀ (τ : Band) {i N : ℕ}
    {q : ↥(box N) → ℝ} {x : ↥(box N)},
    Length.Linear.Clear q x.val (2^(i+d)) → ∀ h0 : (0:Site) ∈ box N,
      pad i x.val ∈ box N ∧ ‖pad i x.val - x.val‖ = (2:ℝ)^i ∧
      Threshold.axial (XY.freeState τ) (2^i) / 4 ≤
        response (Clock.graph τ N) q x (retract h0 (pad i x.val)) ∧
      Long.Cone.Calm.ringFloor (XY.freeState τ) i ≤
        Adaptive.around (Clock.graph τ N) (Adaptive.ring (box N) i) q x := by
  obtain ⟨B,hB,hdrop⟩ := Length.Ratio.Window.drop (by norm_num : (0:ℝ) < 24)
  let d := 12*B+4
  have hd : 4 ≤ d := by unfold d; omega
  refine ⟨d,hd,fun τ i N q x hq h0 => ?_⟩
  let ν := XY.freeState τ
  have hv := Length.Return.Active.band τ
  have hb := in_band τ.property
  have hwide : 12*B ≤ 2^d := (show 12*B ≤ d by unfold d; omega).trans Nat.lt_two_pow_self.le
  have hsize : B*(12*2^i) ≤ 2^(i+d) := by
    rw [← mul_assoc,mul_comm B,pow_add,mul_comm (2^i)]
    exact Nat.mul_le_mul_right _ hwide
  have ht : 6*2^i ≤ 2^(i+d) :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ B*12)) (by rwa [mul_assoc])
  have hfee : 24 * Threshold.axial ν (2^(i+d)) ≤ Threshold.axial ν (12*2^i) :=
    (mul_le_mul_of_nonneg_left (hv.regular.axial_antitone hsize) (by norm_num)).trans
      (hdrop hv _ (by positivity))
  have inside : region x.val (2*2^i) ⊆ box N := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (region_mono x.val (show 2*2^i ≤ 2^(i+d)
      by omega) hz)
    exact hq.room w hw
  have hn : ‖pad i x.val - x.val‖ = (2:ℝ)^i := by
    rw [pad,add_sub_cancel_left,Adaptive.axisStep_norm]
  have hx : Length.Arrival.cube x.val (3*2^i) x := by
    rw [Length.Arrival.cube,sub_self,mem_box_norm,norm_zero]
    exact Nat.cast_nonneg _
  have lower (y : ↥(box N)) (hy : y.val - x.val ∈ box (2*2^i)) :
      spinTwoPoint ν (y.val-x.val) ≤ response (Clock.graph τ N) q x y +
        12 * Threshold.axial ν (2^(i+d)) :=
    Length.Interior.residual hb hq _ _ hx
      (Critical.Cut.box_subset (by omega) hy) ht
  have hp' : pad i x.val - x.val ∈ box (2*2^i) := by
    rw [mem_box_norm,hn]
    push_cast
    exact le_mul_of_one_le_left (by positivity) one_le_two
  have hp := inside (Prediction.mem_region.mpr hp')
  refine ⟨hp,hn,?_,?_⟩
  · have h := lower (retract h0 (pad i x.val)) (by rw [retract_val h0 hp]; exact hp')
    rw [retract_val h0 hp,show pad i x.val - x.val = Adaptive.axisStep i by
      rw [pad,add_sub_cancel_left]] at h
    have he : spinTwoPoint ν (Adaptive.axisStep i) = Threshold.axial ν (2^i) := by
      unfold Adaptive.axisStep Threshold.axial
      push_cast
      rfl
    have ht' : Threshold.axial ν (12*2^i) ≤ Threshold.axial ν (2^i) :=
      hv.regular.axial_antitone (by omega)
    change Threshold.axial ν (2^i) / 4 ≤ _
    linarith only [h,he,hfee,ht',hv.axial_nonneg (2^i)]
  have hz (z : ↥(box N)) (hz : z ∈ Adaptive.ring (box N) i x) :
      Threshold.axial ν (12*2^i) / 4 ≤ response (Clock.graph τ N) q x z := by
    have hy : z.val - x.val ∈ box (2*2^i) := mem_box_norm.mpr
      ((Adaptive.mem_ring.mp hz).2.trans_eq (by push_cast; rfl))
    have hl : Threshold.axial ν (12*2^i) ≤ spinTwoPoint ν (z.val-x.val) :=
      hv.magnetic_order.axis_le ((Charge.Cube.l1_le hy).trans (by omega))
    linarith only [hl,lower z hy,hfee,hv.axial_nonneg (12*2^i)]
  have hsum := Finset.sum_le_sum hz
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  unfold Long.Cone.Calm.ringFloor
  rw [mul_div_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (Adaptive.ring_lower inside)
    (div_nonneg (hv.axial_nonneg _) (by norm_num))) hsum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard
end
