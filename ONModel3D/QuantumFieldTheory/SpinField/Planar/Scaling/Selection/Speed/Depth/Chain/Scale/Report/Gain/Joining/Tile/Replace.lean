module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Experiment
import Mathlib.Tactic.Ring

/-! Pay only the private likelihood of the replaced cell. All the
other factors in the joint law agree, independent of the box size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

variable [Fintype U] {K : Word A m → Law U} {κ δ : ℝ}
    {y z : Sample A U n r} {i : ↥(box r)} {h : combine r m ≤ n}

theorem replace_private (hδ : 0 < δ) (hl : ∀ w u, δ ≤ (K w).mass u)
    (hk : ∀ k, k ≠ i → (record h z).1 k = (record h y).1 k) :
    δ * (batch K (separate h y.1).1).mass y.2 ≤ (batch K (separate h z.1).1).mass z.2 := by
  let f (x : Sample A U n r) (k : ↥(box r)) :=
    (K ((record h x).1 k).1).mass ((record h x).1 k).2
  have he : ∏ k ∈ univ.erase i, f y k = ∏ k ∈ univ.erase i, f z k :=
    prod_congr rfl fun k h => by simp only [f,hk k (mem_erase.mp h).1]
  change δ * ∏ k, f y k ≤ ∏ k, f z k
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (f z) (mem_univ i),he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hδ.le ((K _).le_one _)).trans (hl _ _))
    (prod_nonneg fun _ _ => ((K _).positive _).le)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

theorem replace_cost (hp : ∀ S y, 0 < entries p S y) (hκ : 0 < κ) (hl : Lower p κ)
    (hδ : 0 < δ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (he : (record h z).2 = (record h y).2)
    (hk : ∀ k, k ≠ i → (record h z).1 k = (record h y).1 k) :
    (κ^(box m).card*δ) * (experiment h hp K).mass y ≤ (experiment h hp K).mass z := by
  let P := fun x : Sample A U n r => (batch K (separate h x.1).1).mass x.2
  change (κ^(box m).card*δ) * (entries p (box n) y.1 * P y) ≤ entries p (box n) z.1 * P z
  rw [mul_mul_mul_comm]
  exact mul_le_mul (lower_fine hκ hl he hk) (replace_private hδ hK hk)
    (mul_nonneg hδ.le ((batch K _).positive _).le) (hp _ _).le

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
