module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Linear

/-! A single nonsingleton input contracts even if different
registrations give different coarse sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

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

open Acceleration.Cluster (Budget retained)

theorem half {v : Draw.Mark D} (hD : Draw.Cluster m H v) (hd : D.card = 1)
    (hs : 2 ≤ size D) (hH : 0 ≤ H) (hb : 54*H ≤ width m) :
    2*(output m v).card ≤ size D := by
  obtain ⟨X,rfl⟩ := card_eq_one.mp hd
  have hc := hD.1.connected X (mem_singleton_self _)
  simp only [Register.size,sum_singleton] at hs
  simpa only [output,singleton_biUnion,Register.size,sum_singleton] using
    small hc hH hb hs v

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
      exact (mul_le_mul_of_nonneg_left (term_bound g η hd.1 D.2 hp.one he.2.1 he.2.2
        (positive_size hd)) hw.le).trans (retained hp.one hc hu (ht.symm ▸ hs))
    rw [norm_zero,mul_zero]
    exact pow_nonneg (div_nonneg hc hq.le) _
  exact (finite_price hw.le (pow_nonneg (div_nonneg hc hq.le) _) _ ht).trans
    (Budget.small hp (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
