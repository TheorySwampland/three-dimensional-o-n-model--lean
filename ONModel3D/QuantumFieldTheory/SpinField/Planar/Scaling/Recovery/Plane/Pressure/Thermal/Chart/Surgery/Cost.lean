module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
import Mathlib.Tactic.Linarith

/-! The finite cost of adding any edge list without a geometric chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist (edgeCharge graphWeight_eq)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

theorem union_bound (G : Network V E) (A B : Finset E) :
    |G.value (A ∪ B) - G.value A| ≤ betaChi * B.card := by
  let d := coupling (B \ A)
  let q := edgeCharge G.start G.stop
  have hd (e : E) : 0 ≤ d e := ite_nonneg betaChi_pos.le le_rfl
  have he : XY.decrease (coupling (A ∪ B)) d 1 = coupling A := by
    funext e
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [d, XY.decrease, coupling, ha, hb]
  have hs : ∑ e, d e = (↑(B \ A).card : ℝ) * betaChi := by
    simp only [d, coupling, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hc : ∑ e, d e ≤ betaChi * B.card := by
    rw [hs]
    calc
      _ = betaChi * (↑(B \ A).card : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
        betaChi_pos.le
  have hz (S : Finset E) : XY.partition q (coupling S) 1 = G.partition S := by
    unfold XY.partition partition weight q
    rw [graphWeight_eq]
  have h := XY.partition_bounds q (coupling (A ∪ B)) hd 1 (t := 1) ⟨zero_le_one,le_rfl⟩
  simp only [he, hz] at h
  have hZ := (G.partition_pos (A ∪ B)).ne'
  have hlo := Real.log_le_log (mul_pos (Real.exp_pos _) (G.partition_pos (A ∪ B))) h.1
  have hhi := Real.log_le_log (G.partition_pos A) h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hZ, Real.log_exp] at hlo hhi
  rw [abs_le]
  unfold value
  constructor <;> linarith only [hc,hlo,hhi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Network
end
