module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single support of at least two cells has a strictly
smaller registration. It pays the full high-sector target
even when registered as a singleton. -/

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
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

theorem half (hD : Register.Cluster m H D) (hd : D.card = 1)
    (hs : 2 ≤ size D) (hH : 0 ≤ H) (hb : 54*H ≤ width m) :
    2*(output m D).card ≤ size D := by
  obtain ⟨X,rfl⟩ := card_eq_one.mp hd
  have hc := hD.1.connected X (mem_singleton_self _)
  simp only [Register.size,sum_singleton] at hs
  simpa only [Register.output,singleton_biUnion,Register.size,sum_singleton]
    using Register.title_card hc hH hb hs

theorem layer_small (hp : Paid F η a m H ε q) (Y : Finset Site) (hs : 2 ≤ s) :
    Bundle.weight (q^2) Y * ‖layer g η q Y 1 s‖ ≤ ε/2 * (1/2:ℝ)^s := by
  have hq := one_pos.trans_le hp.one
  have hc := zero_le_one.trans hp.input
  let C := overhead F η a m
  have hw := Bundle.weight_pos (sq_pos_of_pos hq) Y
  have ht (D) (hD : D ∈ fiber m H (anchor Y) s) :
      Bundle.weight (q^2) Y * ‖contribution g η q Y 1 D‖ ≤ (C/q)^s := by
    rw [contribution]
    split
    · rename_i he
      obtain ⟨hd,_,ht⟩ := mem_fiber.mp hD
      have hu := half hd he.2.2 (ht.symm ▸ hs) g.nonneg g.large
      rw [he.2.1] at hu
      rw [← ht]
      exact (mul_le_mul_of_nonneg_left (term_bound g η hd.1 hp.one he.2.1 he.2.2
        (positive_size hd)) hw.le).trans (retained hp.one hc hu (ht.symm ▸ hs))
    rw [norm_zero,mul_zero]
    exact pow_nonneg (div_nonneg hc hq.le) _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Register.fiber_card _ _ _ _)
    (pow_nonneg (div_nonneg hc hq.le) _)).trans (Budget.small hp (by omega))

theorem empty_layer (q : ℝ) (Y : Finset Site) (d : ℕ) : layer g η q Y d 0 = 0 := by
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hc,_,he⟩ := mem_fiber.mp hd
  exact ((positive_size hc).ne' he).elim


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
