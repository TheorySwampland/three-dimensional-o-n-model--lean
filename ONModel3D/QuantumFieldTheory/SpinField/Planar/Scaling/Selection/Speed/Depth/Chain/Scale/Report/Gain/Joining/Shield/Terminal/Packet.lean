module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Weight

/-! A nonempty packet at the terminal height gains the full final activity bound, with no loss proportional to the preceding number of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Register (support width_real)
open Critical (Spacing)
open Acceleration.Support (Layout)
variable (h : Packet H D)
local notation "v" => r*(1/2+δ)
open Slot (Mass)
open Precision
open Precision.Raise (Covered active idle Touched shrinkCost)

variable {A : Type} [Fintype A] {B : Finset Site}
    (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hY : output m D ⊆ Y) (hB : Covered m Y B)
    (d : ∀ X : Finset Site, Activity A (Space F (r*(1/2+δ)) r X) X)
    (U : A → Mass F u)
variable {t : ℝ}
open Real (exp)

theorem entry {I E : Type} [Fintype I] [NormedAddCommGroup E] (p : I → E) (i : I) :
    ‖p i‖ ≤ Activity.size p :=
  single_le_sum (f := fun j => ‖p j‖) (fun _ _ => norm_nonneg _) (mem_univ i)

theorem active_price (hq : 1 ≤ q) (ha : Fast.On q S d t)
    (hs : D ⊆ S) (ht : 0 ≤ t) (x : Touched A h) :
    ‖active g η h d x‖ ≤ exp η.val * t^D.card := by
  refine ((entry _ x).trans (Raise.active_cost g η h d)).trans ?_
  refine mul_le_mul_of_nonneg_left ((Raise.cost_product h d (zero_lt_one.trans_le hq) ha hs).trans ?_)
    (Real.exp_pos _).le
  exact mul_le_of_le_one_left (pow_nonneg ht _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hq)))

theorem active_small (hq : 1 ≤ q) (ha : Fast.On q S d t)
    (hs : D ⊆ S) (ht : 0 ≤ t) (ht' : t ≤ 1) (hD : D.Nonempty) (x : Touched A h) :
    ‖active g η h d x‖ ≤ exp η.val * t :=
  (active_price g η h d hq ha hs ht x).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one ht ht' (card_pos.mpr hD)).trans_eq (pow_one _)) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal
end
