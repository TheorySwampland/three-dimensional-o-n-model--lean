module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Weight
import Mathlib.Tactic.Positivity

/-! Charge all the titles meeting a parent by the children of that parent. The cost of one support is exponentially decreasing in the number of sites beyond the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Precision.Count (constant fee weighted)

theorem title_size {X : Finset Site} (hx : X.Nonempty) (m : ℕ) :
    (title m X).card ≤ X.card := by
  rw [title]
  split
  · rw [card_singleton]
    exact card_pos.mpr hx
  exact card_image_le

theorem title_weight (hs : ∀ X ∈ S, Connected H X) (m : ℕ)
    {f : Finset Site → ℝ} (hf : ∀ X, 0 ≤ f X) (y : Site) :
    ∑ X ∈ S with y ∈ title m X, f X ≤
      ∑ x ∈ Block.tile 0 m y, ∑ X ∈ S with x ∈ X, f X := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun X hX => ?_
  split
  · rename_i hy
    obtain ⟨x,hx,ht⟩ := child (hs X hX).1 hy
    refine le_trans ?_ (single_le_sum (f := fun i => if i ∈ X then f X else 0)
      (fun _ _ => ite_nonneg (hf X) le_rfl) ht)
    rw [ite_eq_left hx]
  exact sum_nonneg fun _ _ => ite_nonneg (hf X) le_rfl

def allowance (m : ℕ) (H : ℝ) := (box m).card * fee H 2

theorem budget (hs : ∀ X ∈ S, Connected H X) (m : ℕ)
    {w : Finset Site → ℂ} {a K : ℝ}
    (hk : 0 ≤ K) (ha : constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, ‖w X‖ * exp (a*(X.card-1:ℕ)) ≤ K) (y : Site) :
    ∑ X ∈ S with y ∈ title m X, ‖w X‖ * exp (2*X.card) ≤ allowance m H*K := by
  refine (title_weight hs m (fun _ => by positivity) y).trans ?_
  refine (sum_le_sum fun x _ => weighted (w := fun X => ‖w X‖) hs hk ha hw x).trans_eq ?_
  have he : (Block.tile 0 m y).card = (box m).card := card_map _
  rw [sum_const,nsmul_eq_mul,he,allowance,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
