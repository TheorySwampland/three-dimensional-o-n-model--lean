module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Mix

/-! The product of the two signed measures needs no extra price before the parent dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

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
open Slot (price_pos)
open MeasureTheory
variable {B : Finset Site} (ht : 1/2+δ+u ≤ 1) (hd : Disjoint X B)
local notation "v₀" => r*(1/2+δ)

def ratio (w : Pair F r u δ X B) :=
  Slot.price F η.val (Flow.join w.1.val w.2.val) /
    (Slot.price F η.val w.1.val * Slot.price F η.val w.2.val)

theorem measurable_ratio : Measurable (ratio (F := F) (r := r) (u := u) (δ := δ)
    (X := X) (B := B) η) :=
  ((Slot.measurable_price F η.val).comp (measurable_join.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)))).div
      (((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_fst)).mul
        ((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_snd)))

theorem ratio_le (w : Pair F r u δ X B) : |ratio η w| ≤ 1 := by
  have h := mul_pos (price_pos F η.val w.1.val) (price_pos F η.val w.2.val)
  rw [ratio,abs_of_pos (div_pos (price_pos _ _ _) h),div_le_one h]
  exact Slot.price_join F η.nonneg _ _

def attach : N (Pair F r u δ X B) →L[ℝ] Space F (v₀) r (X ∪ B) :=
  N.push (mix g ht hd) (ratio η) (measurable_mix g ht hd) (measurable_ratio η)
    zero_le_one (ratio_le η)

theorem attach_bound (P : Space F (v₀) r X) (Q : Space F (r*u) r B) :
    ‖attach g η ht hd (N.product P Q)‖ ≤ ‖P‖ * ‖Q‖ := by
  have h : ‖attach g η ht hd‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _
  exact ((attach g η ht hd).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (N.norm_product_le P Q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
