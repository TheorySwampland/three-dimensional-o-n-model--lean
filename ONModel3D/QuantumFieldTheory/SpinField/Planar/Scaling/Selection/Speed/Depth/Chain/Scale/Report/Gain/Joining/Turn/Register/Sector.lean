module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Separate

/-! At degree one, every layer above the first uses only the
nonsingleton sector, for each assignment of parent sites. -/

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

variable {x z : ℝ × Pair F u r} (he : x.2.1.2 = z.2.1.2)
include he

theorem term_sector (v : Draw.Mark D) (q : ℝ) (hy : output m v = Y) (hd : D.card = d)
    (hs : ∀ X ∈ D, 2 ≤ X.card) :
    term g η h v q hy hd (fun _ => x) = term g η h v q hy hd (fun _ => z) := by
  subst Y d
  change merge g η h v q (fun _ => x.2) = merge g η h v q (fun _ => z.2)
  rw [merge_apply,merge_apply]
  exact congrArg (Bundle.extend F r g.room _)
    (congrArg ((placement g h v).product η g.protect g.small) (funext fun i =>
      Acceleration.Cluster.entry_same he q (hs _ (h.enumerate i).property)))

theorem layer_same (q : ℝ) (Y : Finset Site) (hs : 2 ≤ s) :
    layer g η q Y 1 s (fun _ => x) = layer g η q Y 1 s (fun _ => z) := by
  rw [layer,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun p hp => ?_
  rw [_root_.smul_apply,_root_.smul_apply]
  refine congrArg (price p.1 • ·) ?_
  unfold contribution
  split
  · rename_i hm
    refine term_sector g η hm.1.1 he p.2 q _ _ ?_
    have ht := (mem_fiber.mp hp).2.2
    intro X hx
    obtain ⟨Z,hZ⟩ := card_eq_one.mp hm.2.2
    rw [hZ,size,sum_singleton] at ht
    rw [hZ] at hx
    obtain rfl := mem_singleton.mp hx
    exact ht.symm ▸ hs
  rfl

theorem tail_same (hp : Paid F η a m H ε q) (Y : Finset Site) :
    tail g η q Y (fun _ => x) = tail g η q Y (fun _ => z) := by
  have hs := (summable_nat_add_iff 2).mpr (converges g η hp Y 1).1
  rw [tail,ContinuousMultilinearMap.tsum_eval hs,ContinuousMultilinearMap.tsum_eval hs]
  exact tsum_congr fun i => layer_same g η he q Y (Nat.le_add_left 2 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
