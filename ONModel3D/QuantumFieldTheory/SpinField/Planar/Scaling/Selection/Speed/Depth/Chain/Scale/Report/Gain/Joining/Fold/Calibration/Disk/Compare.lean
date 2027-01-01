module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Common

/-! Compare coefficients of the two masked tables on their common domain and sum with the drawing probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

variable {E : ℝ} {d : ℕ}

theorem sum_error {ι : Type} (s : Finset ι) {f g : ι → ℂ}
    (hE : 0 ≤ E) (hn : s.card ≤ n) (h : ∀ i ∈ s, ‖f i - g i‖ ≤ E) :
    ‖(∑ i ∈ s, f i) - ∑ i ∈ s, g i‖ ≤ n * E := by
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans (by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hE))

theorem price_error (ht : Acceleration.Register.Packet H T) {x y : ℂ}
    (h : ‖x-y‖ ≤ E) :
    ‖(Draw.price T:ℂ)*x - (Draw.price T:ℂ)*y‖ ≤ E := by
  have hv := Draw.possible ht
  have hb : Draw.price T ≤ 1 := by
    unfold Draw.price
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Draw.Mark T))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Draw.price_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans h

structure Compared (H B E : ℝ) (D D' : Finset (Finset Site))
    (z z' : Reading) (i d : ℕ) : Prop where
  left : Silent H D z i d
  right : Silent H D' z' i d
  error : ∀ T ∈ packets H D, d + size T ≤ i → Packet.inside (support T) B → ‖z T-z' T‖ ≤ E

theorem Compared.masked (h : Compared H B E D D' z z' i d)
    (hE : 0 ≤ E) (hc : Common B D D')
    (ht : Acceleration.Register.Packet H T) (hs : Packet.inside (support T) B) :
    ‖mask D z T-mask D' z' T‖ ≤ E := by
  rw [mask,mask]
  by_cases hT : T ⊆ D
  · have hT' := (hc.packet hs).mp hT
    rw [ite_eq_left hT,ite_eq_left hT']
    rcases le_or_gt (d+size T) i with hi|hi
    · exact h.error T (mem_packets.mpr ⟨hT,ht⟩) hi hs
    rw [h.left T (mem_packets.mpr ⟨hT,ht⟩) hi,
      h.right T (mem_packets.mpr ⟨hT',ht⟩) hi,sub_self,norm_zero]
    exact hE
  rw [ite_eq_right hT,ite_eq_right (mt (hc.packet hs).mpr hT),sub_self,norm_zero]
  exact hE

theorem child_eq (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : Packet.contains (U j) (Packet.central m N j)) (hu' : Packet.contains (U' j) (Packet.central m N j))
    (ht : Packet.inside (support T) (Packet.central m N (j+1))) :
    childSum m H (labels H U j) D z v T = childSum m H (labels H U' j) D z v T := by
  simpa only [childSum,Complex.real_smul] using Draw.central_sum g hj hu hu' ht
    (fun Q => mask D z (v.1 ∪ Q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
