module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Count all packets contributing to one parent support
through a fixed root. Their growth is paid by the margin
between the input and output weights. -/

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

theorem Scheme.nonneg (g : Scheme F u r H δ m a) : 0 ≤ H :=
  (by norm_num : (0:ℝ) ≤ 6).trans g.geometry.range

theorem Scheme.large (g : Scheme F u r H δ m a) : 54*H ≤ width m := by
  refine (le_add_of_nonneg_right (div_nonneg g.geometry.radius g.geometry.step.le)).trans
    (g.geometry.large.trans ?_)
  exact mul_le_of_le_one_left (width_real m).le (by linarith only [g.geometry.thin])

abbrev Paid (F : Frame κ) (η : Wide) (a m : ℕ) (H ε q : ℝ) :=
  Budget (constant m H) (overhead F η a m) ε q

theorem payment (F : Frame κ) (η : Wide) (a m : ℕ) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ q in atTop, Paid F η a m H ε q :=
  prices (Register.constant_one _ _) (overhead_one _ _ _ _) he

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
      have hu := hd.1.output_card g.nonneg g.large
      rw [he.2.1,he.2.2] at hu
      rw [← hs]
      exact (mul_le_mul_of_nonneg_left (term_bound g η hd.1 hp.one he.2.1 he.2.2
        (positive_size hd)) hw.le).trans (usual hp.one hc hu)
    rw [norm_zero,mul_zero]
    have hc' : 0 ≤ C := hc
    positivity
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Register.fiber_card _ _ _ _) (pow_nonneg
      (div_nonneg hc hq.le) _)).trans (Budget.large hp s)) (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
