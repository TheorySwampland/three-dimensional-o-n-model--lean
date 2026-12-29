module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The annular estimate uses one critical transverse bound for all couplings.
Only the joint bond measure and the endpoint moment depend on the actual coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open WallGate
open Length (in_band)
open Classical

theorem annular_rate (ht : Current.BoundedTwist) :
    ∃ a C K : ℝ, ∃ N : ℕ, 2 < a ∧ 0 ≤ C ∧
      ∀ (β : Length.Band) (t L : ℕ), N ≤ t → 64*(64*t) ≤ L → K*t ≤ L →
        ∀ Λ : Finset Site, window t L ⊆ Λ →
          loss β Λ (window t L) (cubeWall (64*t)) (cubeWall L) ≤
            C * ((t:ℝ)/L)^a := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  obtain ⟨M,hM,d,hd⟩ := Infrared.Arm.End.uniform ht
  let D := C * (1024:ℝ)^σ
  refine ⟨σ*4,M * (2*D)^4,1024*K,d+1,by linarith,by positivity,?_⟩
  intro β t L hdt hL hfar Λ hΛ
  have ht' : 1 ≤ t := by omega
  have ha : box L \ box (64*t-1) ⊆ window t L := by
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx,fun hx => hx'
      (Band.Bridge.box_mono (by omega : 4*t ≤ 64*t-1) hx)⟩
  have hp' := Band.strict_power hp (by linarith : 0 ≤ σ) hC.le ht' hL hfar
  have hi := (in_band β.property).1.le
  have hc := Infrared.Arm.response_of_critical hp' (Band.disjoint_ends ht' hL) hi β.property.2
  have hf := Infrared.Arm.four_bound (by omega : 1 ≤ 64*t) hL Finset.sdiff_subset ha hΛ
    hi β.property.2 (by positivity) hc
  have hm := hd β hi β.property.2 (4*t) (64*t) L (by omega) (by omega) (by omega) Λ hΛ
  unfold loss
  refine hf.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_)
  have he : ((t:ℝ)/L)^(σ*4) = (((t:ℝ)/L)^σ)^4 := by
    simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (t:ℝ)/L) σ 4
  rw [he]
  dsimp only [D]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
end
