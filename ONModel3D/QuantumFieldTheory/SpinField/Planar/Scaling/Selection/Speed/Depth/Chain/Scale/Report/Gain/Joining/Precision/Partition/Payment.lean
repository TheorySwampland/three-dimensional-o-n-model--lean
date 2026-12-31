module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Cost
import Mathlib.Tactic.Positivity

/-! Count retained costs on parent sites. The number of children
in a parent is charged once to the overall mesh allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Reference
open Acceleration.Register (Geometry title output lattice)
open Translation.Packet (Choice choices assemble attached packets Includes advance)
open Translation.Vacuum (available distant)
open Shield.Frontier.Letter (Mesh Register)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z : ℝ}
    {S P D V T : Finset (Finset Site)} {M : Finset Site}
    {R : Register Site} {v : ℕ → ℝ}

open Translation.Packet (title_weight allowance)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)

variable {Q E : Region → Type} [∀ X, Fintype (Q X)] [∀ X, NormedAddCommGroup (E X)]
    {d : ∀ X, Q X → E X}

theorem budget (hs : ∀ X ∈ S, Count.Connected H X) (m : ℕ) (hk : 0 ≤ K)
    (ha : Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, payment d X * exp (a*(X.card-1:ℕ)) ≤ K) (y : Site) :
    ∑ X ∈ S with y ∈ title m X, payment d X * exp (2*X.card) ≤ allowance m H*K := by
  refine (title_weight hs m (fun X => mul_nonneg (nonneg (d X)) (Real.exp_pos _).le) y).trans ?_
  refine (sum_le_sum fun x _ => Count.weighted hs hk ha hw x).trans_eq ?_
  have he : (Block.tile 0 m y).card = (box m).card := card_map _
  rw [sum_const,nsmul_eq_mul,he,allowance,mul_assoc]

theorem scheduled_budget {D : ℕ → ℝ} {i M : ℕ} {c : ℝ}
    (hd : Fast.Priced D (width m) M c) (hb : 2 ≤ (width m:ℝ))
    (hm : 0 < M) (hc : 0 ≤ c) (hs : ∀ X ∈ S, Count.Connected H X) (hk : 0 ≤ D (i+j))
    (ha : Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, payment d X * exp (a*(X.card-1:ℕ)) ≤ D (i+j)) (y : Site) :
    ∑ X ∈ S with y ∈ title m X, payment d X * exp (2*X.card) ≤
      schedule (allowance m H*c) ((((width m:ℝ)^M)⁻¹)^i) j :=
  (budget hs m hk ha hw y).trans
    (hd.tail hb hm hc (mul_nonneg (Nat.cast_nonneg _) (Count.fee_pos H 2).le) i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
