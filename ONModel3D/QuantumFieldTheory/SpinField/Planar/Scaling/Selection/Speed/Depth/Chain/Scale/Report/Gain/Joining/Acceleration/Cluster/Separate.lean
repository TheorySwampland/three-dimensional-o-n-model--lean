module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Expansion

/-! At degree one all packets with at least two occupied
sites read only the multi-cell component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000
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

variable {x z : ℝ × Pair F u r} (he : x.2.1.2 = z.2.1.2)
include he

theorem entry_same (q : ℝ) (hx : 2 ≤ X.card) :
    entry F u r q m H D X x.2 = entry F u r q m H D X z.2 := by
  have hn : ¬ Isolated m H D X := fun h => by have := h.1; omega
  rw [entry,dite_eq_right hn]
  apply cast_same
  change Bundle.view F u r _ X x.2.1 = Bundle.view F u r _ X z.2.1
  rw [Bundle.view,dite_eq_left hx,Bundle.higher_apply,Bundle.higher_apply,he]

theorem term_same (q : ℝ) (hy : output m D = Y) (hd : D.card = d)
    (hs : ∀ X ∈ D, 2 ≤ X.card) :
    term g η h q hy hd (fun _ => x) = term g η h q hy hd (fun _ => z) := by
  subst Y d
  change merge g η h q (fun _ => x.2) = merge g η h q (fun _ => z.2)
  rw [merge_apply,merge_apply]
  exact congrArg (Bundle.extend F r g.room _)
    (congrArg ((layout g h).product η g.protect g.small) (funext fun i =>
      entry_same he q (hs _ (h.enumerate i).property)))

theorem layer_same (q : ℝ) (Y : Finset Site) (hs : 2 ≤ s) :
    layer g η q Y 1 s (fun _ => x) = layer g η q Y 1 s (fun _ => z) := by
  rw [layer,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun D hD => ?_
  unfold contribution
  split
  · rename_i hm
    refine term_same g η hm.1.1 he q _ _ ?_
    have ht := (mem_fiber.mp hD).2.2
    obtain ⟨X,rfl⟩ := card_eq_one.mp hm.2.2
    simp only [Register.size,sum_singleton] at ht
    intro Z hz
    obtain rfl := mem_singleton.mp hz
    exact ht.symm ▸ hs
  rfl

theorem tail_same (hp : Paid F η a m H ε q) (Y : Finset Site) :
    tail g η q Y (fun _ => x) = tail g η q Y (fun _ => z) := by
  have hs := (summable_nat_add_iff 2).mpr (converges g η hp Y 1).1
  rw [tail,ContinuousMultilinearMap.tsum_eval hs,ContinuousMultilinearMap.tsum_eval hs]
  exact tsum_congr fun i => layer_same g η he q Y (Nat.le_add_left 2 i)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
