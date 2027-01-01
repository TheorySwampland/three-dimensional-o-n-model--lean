module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Freeze
import Mathlib.Tactic.Positivity

/-! A normalized child reading returns its coefficient when the marked weight is restored. The support order is paid by the same power at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Attach (retained keep)
variable {w : Finset Site → ℂ} {q : Reading}

variable {A K s : ℝ} {t : ℂ}

theorem priced_weight (hs : ‖t‖ ≤ s) (hx : X.Nonempty)
    (hw : ‖w X‖ * s^(X.card-1) * exp (A*(X.card-1:ℕ)) ≤ K) :
    ‖weight w t X‖ * exp (A*(X.card-1:ℕ)) ≤ K * ‖t‖ := by
  have hp := card_pos.mpr hx
  have he : ‖t‖^X.card = ‖t‖^(X.card-1) * ‖t‖ := by
    rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [weight,norm_mul,norm_pow,he,← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hw) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs _) (norm_nonneg _))
    (Real.exp_pos _).le

theorem combine (hH : 0 ≤ H) (hj : j ≤ ℓ/4)
    (F : Finset (Finset Site) → Leaf)
    (hq : ∀ V ∈ branches m H (labels H U j) D M, q V =
      series m H U (j+1) (nextMark m M V) (remainder m H U j M V) (F V) n t)
    (hf : ∀ V ∈ branches m H (labels H U j) D M,
      push f V = fun L z => scale w V * F V L z) :
    retainedValue m hH (labels H U j) D M (weight w t) q ℓ j =
      series m H U j M D f (n+1) t := by
  rw [kept hH hj,series,Finset.sum_apply]
  refine sum_congr rfl fun V hv => ?_
  rw [weight_prod,hq V hv,Pi.mul_apply,hf V hv,series_scale,mul_comm (scale ..),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
