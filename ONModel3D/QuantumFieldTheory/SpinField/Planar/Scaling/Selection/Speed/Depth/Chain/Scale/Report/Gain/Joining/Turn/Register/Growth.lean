module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Bound
import Mathlib.Tactic.Positivity

/-! Bound the full moving array in the original geometric norm. -/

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

open Acceleration.Cluster (Budget usual retained)

theorem layer_bound (hp : Paid F η a m H ε q) (Y : Finset Site) (d s : ℕ) :
    Bundle.weight (q^2) Y * ‖layer g η q Y d s‖ ≤ (q^3)^d * (1/2:ℝ)^s := by
  have hq := one_pos.trans_le hp.one
  have hc := zero_le_one.trans hp.input
  let C := overhead F η a m
  have hw := Bundle.weight_pos (sq_pos_of_pos hq) Y
  have ht (D) (hD : D ∈ fiber m H (anchor Y) s) :
      Bundle.weight (q^2) Y * ‖contribution g η q Y d D‖ ≤ (q^3)^d * (C/q)^s := by
    rw [contribution]
    split
    · rename_i he
      obtain ⟨hd,_,hs⟩ := mem_fiber.mp hD
      have hu := output_card D.2 hd.1 g.nonneg g.large
      rw [he.2.1,he.2.2] at hu
      rw [← hs]
      exact (mul_le_mul_of_nonneg_left (term_bound g η hd.1 D.2 hp.one he.2.1 he.2.2
        (positive_size hd)) hw.le).trans (usual hp.one hc hu)
    rw [norm_zero,mul_zero]
    have hc' : 0 ≤ C := hc
    positivity
  refine (finite_price hw.le (mul_nonneg (pow_nonneg (pow_nonneg hq.le 3) d)
    (pow_nonneg (div_nonneg hc hq.le) _)) _ ht).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Budget.large hp s) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
