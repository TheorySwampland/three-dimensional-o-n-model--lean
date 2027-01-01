module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Size

/-! Discard the empty degree and sum an arbitrary uniform bound over
the weighted fiber before using the geometric reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

theorem positive_size {v : Draw.Mark D} (hc : Draw.Cluster m H v) : 0 < size D := by
  rw [← hc.1.support_card]
  exact card_pos.mpr hc.input.1

theorem positive_degree {v : Draw.Mark D} (hc : Draw.Cluster m H v) : 0 < D.card := by
  obtain ⟨y,hy⟩ := hc.2.1
  obtain ⟨X,hX,_⟩ := mem_output.mp hy
  exact card_pos.mpr ⟨X,hX⟩

theorem layer_zero (q : ℝ) (Y : Finset Site) (s : ℕ) : layer g η q Y 0 s = 0 := by
  refine sum_eq_zero fun p _ => ?_
  have hn : ¬ Matches m H Y 0 p := fun he => (positive_degree he.1).ne' he.2.2
  rw [contribution,dite_eq_right hn]
  exact ContinuousMultilinearMap.ext fun _ => smul_zero _

theorem empty_layer (q : ℝ) (Y : Finset Site) (d : ℕ) : layer g η q Y d 0 = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hc,_,he⟩ := mem_fiber.mp hp
  exact ((positive_size hc).ne' he).elim

theorem finite_price {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : Site} {w : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C) (f : Marked → E)
    (ht : ∀ p ∈ fiber m H y s, w * ‖f p‖ ≤ C) :
    w * ‖∑ p ∈ fiber m H y s, price p.1 • f p‖ ≤ constant m H ^ s * C := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber_price m H y s) hC)
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [norm_smul,Real.norm_of_nonneg (price_nonneg _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht p hp) (price_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
