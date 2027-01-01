module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Pairing.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total

/-! A token occupies a single input chart. Its cost there is the
original slot price. A bound established at the narrowest width
holds at every intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ : Type} {F : Frame κ} {u r B b : ℝ} {X : Finset Site}
    {η θ : Wide} {l k n : ℕ}
    {D : Insertion F u r X η θ B} {T : Insertion.Reading F u r X}

open Precision.Forest (totalPrice)
open Acceleration.Support (Fiber)

def identityLayout (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Acceleration.Support.Layout F u u r r (fun _ : Fin 1 => X) X where
  center := fun _ => 0
  scale := fun _ => ⟨1,one_pos⟩
  small := fun _ => le_rfl
  period := fun _ => ⟨0,(zpow_zero _).symm⟩
  inside := by
    intro _ x hx
    exact ⟨x,hx,by simp⟩
  apart := fun i j h => False.elim (h (Subsingleton.elim i j))

theorem family_eq (w : Fiber F u r X) :
    (identityLayout F u r X).family (fun _ => w) = (fun _ => w.val) := by
  funext i
  refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
  change Scaling.Selection.Letter.Period.Magnetic.Placement.shift 0 ((w.val.2 j).scale ⟨1,one_pos⟩) = _
  rw [Flow.scale_one]
  cases w.val.2 j <;> simp [Scaling.Selection.Letter.Period.Magnetic.Placement.shift]

theorem single_price (w : Fiber F u r X) (η : Wide) :
    totalPrice F u r (fun _ : Fin 1 => X) η (fun _ => w) = Slot.price F η.val w.val := by
  simp [totalPrice]

theorem scaled (hs : Insertion.Scaled T η θ) {a : Wide}
    (ha : η.val ≤ a.val) (ha' : a.val ≤ θ.val) (w : Token F u r X)
    (h : |Slot.price F η.val (chart w).val * T η 0 w| ≤
      b * Slot.price F η.val (chart w).val) :
    |T a 0 w| ≤ b := by
  have hp := Slot.price_pos F η.val (chart w).val
  rw [abs_mul,abs_of_pos hp,mul_comm b] at h
  have ht := le_of_mul_le_mul_left h hp
  have he : T a 0 w = damp F (a.val-η.val) (chart w).val * T η 0 w := by
    apply mul_left_cancel₀ (Slot.price_pos F a.val (chart w).val).ne'
    rw [← mul_assoc,price_damp,sub_sub_cancel,hs.scale η a le_rfl ha ha']
  rw [he,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (damp_bound F (sub_nonneg.mpr ha) _)).trans ht

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
