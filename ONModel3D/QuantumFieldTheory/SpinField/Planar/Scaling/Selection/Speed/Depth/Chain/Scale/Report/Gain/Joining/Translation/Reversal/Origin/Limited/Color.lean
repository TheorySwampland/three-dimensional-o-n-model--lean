module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Mask

/-! Separate the prescribed inner colors and the ordered exterior colors according to the actual complement in the observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

open Joining.Translation.Reversal.Origin (subword outsideWord)
variable {A : Type}

def colors (hX : X ⊆ V) : (↥V → A) ≃ (↥X → A) × (Fin (V \ X).card → A) where
  toFun w := (subword hX w,outsideWord (sdiff_subset : V \ X ⊆ V) w)
  invFun p i := if hi : i.val ∈ X then p.1 ⟨i.val,hi⟩
    else p.2 ((V \ X).equivFin ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩)
  left_inv w := by
    funext i
    dsimp only
    split
    · rfl
    simp only [outsideWord,Equiv.symm_apply_apply]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [subword,dite_eq_left i.property]
    have hi := (mem_sdiff.mp ((V \ X).equivFin.symm i).property).2
    simp only [outsideWord,dite_eq_right hi]
    exact congrArg p.2 ((V \ X).equivFin.apply_symm_apply i)

variable [Fintype A]

theorem regroup (hX : X ⊆ V) (g : (↥V → A) → ℝ) (κ₀ : (↥X → A) → ℝ) :
    (∑ w, g w * κ₀ (subword hX w)) =
      ∑ x, (∑ y, g ((colors hX).symm (x,y))) * κ₀ x := by
  rw [← Equiv.sum_comp (colors hX).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have he := congrArg Prod.fst ((colors (A := A) hX).apply_symm_apply (x,y))
  exact congrArg (fun z => g ((colors hX).symm (x,y)) * κ₀ z) (show subword hX ((colors hX).symm (x,y)) = x from he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
