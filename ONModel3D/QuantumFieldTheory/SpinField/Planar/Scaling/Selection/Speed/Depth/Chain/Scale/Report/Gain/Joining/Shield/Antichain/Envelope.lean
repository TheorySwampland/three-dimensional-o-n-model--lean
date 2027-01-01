module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Scheduled
import Mathlib.Tactic.Positivity

/-! Pay for every occupied slot before deciding whether the slot is an actual component or a marker for a row correction. The latter can be nonzero at a site with zero original activity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision (schedule)
open Precision.Partition (Region Objects payment)
open Turn
open Real (exp log)
variable {m M i j : ℕ} {K H q : ℝ} {S : Objects}

def envelope (m M : ℕ) (q K : ℝ) (j : ℕ) (X : Finset Site) :=
  K * (((width m:ℝ)^M)⁻¹)^j / (q^2)^(X.card-1)

theorem envelope_nonneg (hK : 0 ≤ K) (X : Finset Site) : 0 ≤ envelope m M q K j X := by
  unfold envelope
  positivity

theorem envelope_pos (hq : 0 < q) (hK : 0 < K) (X : Finset Site) : 0 < envelope m M q K j X := by
  have := width_pos m
  unfold envelope
  positivity

theorem envelope_cost (hq : 0 < q) (X : Finset Site) :
    envelope m M q K j X * exp (log (q^2)*(X.card-1:ℕ)) =
      K * (((width m:ℝ)^M)⁻¹)^j := by
  rw [envelope,Real.exp_mul_natCast,Real.exp_log (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem envelope_priced (hs : ∀ X ∈ S, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M) (i j : ℕ) :
    Draw.Priced m S (envelope m M q K (i+j))
      (schedule (Translation.Packet.allowance m H*K) ((((width m:ℝ)^M)⁻¹)^i) j) := by
  have hc : Precision.Fast.Priced (fun n => K * (((width m:ℝ)^M)⁻¹)^n) (width m) M K :=
    fun _ => le_rfl
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  intro y
  refine (Draw.payment_bound hs m (envelope_nonneg hK) y).trans ?_
  refine le_trans ?_ (hc.tail hb hM hK hA i j)
  have hw (X : Finset Site) (_ : X ∈ S) :
      envelope m M q K (i+j) X * exp (log (q^2)*(X.card-1:ℕ)) ≤ K * (((width m:ℝ)^M)⁻¹)^(i+j) :=
    (envelope_cost hq X).le
  refine (sum_le_sum fun x _ => Precision.Count.weighted hs (by positivity) ha hw x).trans_eq ?_
  have he : (Stress.Fixed.Construction.Mesh.Root.Block.tile 0 m y).card = (box m).card := card_map _
  rw [sum_const,nsmul_eq_mul,he,Translation.Packet.allowance,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
