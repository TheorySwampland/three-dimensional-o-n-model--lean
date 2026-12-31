module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Packet
import Mathlib.Tactic.Positivity

/-! Sum the original occupancies in the deterministic
translation-compatible order. Isolating a site changes its
chart, but leaves its contribution to the count unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {η : Wide}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (h : Packet H D)

theorem site_sum (f : Finset Site → ℕ) :
    ∑ i, f (site h i) = ∑ X ∈ D, f X := by
  rw [← sum_attach D f]
  exact Fintype.sum_equiv h.enumerate (fun i => f (site h i)) (fun X => f X.val) (fun _ => rfl)

theorem size_eq : ∑ i, (site h i).card = size D := site_sum h _

theorem size_lower (h : Packet H D) : D.card ≤ size D := by
  rw [Register.size]
  simpa only [sum_const,smul_eq_mul,mul_one] using
    (sum_le_sum (s := D) (f := fun _ => 1) (g := Finset.card) (fun X hX => card_pos.mpr (h.connected X hX).1))

theorem source_size (X : Finset Site) :
    (Register.source m H D X).card = X.card := by
  rw [Register.source]
  split
  · rename_i he
    rw [card_singleton,he.1]
  rfl

theorem input_price (q : ℝ) :
    ∏ i, (Bundle.weight (q^2) (site h i))⁻¹ = ((q^2)^(size D-D.card))⁻¹ := by
  rw [prod_inv_distrib]
  unfold Bundle.weight
  rw [prod_pow_eq_pow_sum]
  have he : ∑ i, ((site h i).card-1) = size D-D.card := by
    have hh : ∑ i, ((site h i).card-1+1) = size D := by
      refine Eq.trans (sum_congr rfl fun i _ => Nat.sub_add_cancel ?_) (size_eq h)
      exact card_pos.mpr (h.connected _ (h.enumerate i).property).1
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
    omega
  rw [he]

theorem entries (hq : 1 ≤ q) :
    ∏ i, ‖entry F u r q m H D (site h i)‖ ≤ ((q^2)^(size D-D.card))⁻¹ :=
  (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => entry_bound hq)).trans_eq (input_price h q)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
