module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Packet

/-! The unchanged letters cost only the volume of the fixed final box. Intermediate plates do not enter the price. -/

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

def letterPrice (F : Frame κ) (η : Wide) (r K : ℝ) (Y : Finset Site) :=
  exp η.val * (max 1 (shrinkCost F η r * K))^Y.card

theorem letterPrice_pos (F : Frame κ) (η : Wide) (r K : ℝ) (Y : Finset Site) :
    0 < letterPrice F η r K Y :=
  mul_pos (Real.exp_pos _) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)

theorem idle_price (hK : Activity.size U ≤ K) (hB : B ⊆ Y) (x : Fin B.card → A) :
    ‖idle g η hr hp U B x‖ ≤ letterPrice F η r K Y := by
  refine ((entry _ x).trans (Raise.idle_cost (B := B) g η hr hp U)).trans ?_
  have h₁ : 0 ≤ shrinkCost F η r := Real.rpow_nonneg g.geometry.step.le _
  have h₂ : 0 ≤ Activity.size U := sum_nonneg fun _ _ => norm_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hh : shrinkCost F η r * Activity.size U ≤ max 1 (shrinkCost F η r * K) :=
    (mul_le_mul_of_nonneg_left hK h₁).trans (le_max_right _ _)
  exact (pow_le_pow_left₀ (mul_nonneg h₁ h₂) hh _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (card_le_card hB))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal
end
