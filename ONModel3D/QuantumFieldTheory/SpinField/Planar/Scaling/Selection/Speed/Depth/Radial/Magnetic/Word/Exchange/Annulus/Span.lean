module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two protected items enclosing the endpoints save one period in the relative coordinate bound. That space will contain the displaced reference site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

set_option maxHeartbeats 1200000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Survey (extentBox thickness shell Index stop ring)
open Layout (budget diameter inner outer)
open Expense (Position pointKernel)
open Recovery.Layer.Band.Tree (extent combine)
open Selection.Return.Local.Digit.Hole (ancestor)
open Meet.Erase (inputs)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m g j d t H : ℕ} {K : Channel (width m) A}
    {p u x : Site} {a a' : Signal.Mark} {ρ : Spacing}
    {P : Kernel (↥(box (extentBox m j)) → A) I}
    {V : Kernel (↥(box (extentBox m j)) → A) J}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "c" => Entry.cost 1 j
local notation "D" => (inner m j d p : Set Site)

open Network Network.Diagram
open Magnetic.Word.Geometry (Allowed scene loc unit Ready)
open QFTInfra.Foundation (radius)
open Contact (Words marks)
open Network.Flow.Mark (Book)
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {τ : F.Tone}
    {w : Words τ} {ε : ℝ}

namespace Annulus

theorem spread (hA : 1 ≤ F.protect) (i j : Fin τ.val.val.1) :
    let f := τ.val.val.2
    4 * (f i).last F.ratio.val +
      radius ((f i).center - (f j).center) + 4 * (f j).last F.ratio.val ≤ 8*F.period := by
  let f := τ.val.val.2
  let R := F.ratio.val
  have hr : 1 ≤ R := one_le_pow₀ F.period_gt.le
  have hs (i) : (f i).last R ≤ F.period :=
    (Flow.last_le_breadth R f i).trans τ.val.property.2.2.le
  have hp (i) := le_mul_of_one_le_left ((f i).last_pos hr).le hA
  have hh (i) := (Flow.Item.hole_le hA (f i)).trans (Flow.Item.first_le hr _)
  have hu := (Flow.distance_le_breadth R f i j).trans τ.val.property.2.2.le
  have hd := Mobius.radius_nonneg ((f i).center - (f j).center)
  change 4 * (f i).last R + radius ((f i).center - (f j).center) + 4 * (f j).last R ≤ _
  by_cases he : i = j
  · subst j
    rw [sub_self,show radius (0 : QFTInfra.Foundation.Point 2) = 0 by simp [QFTInfra.Foundation.radius]]
    linarith only [hs i]
  rcases τ.val.property.1 he with h|h|h
  · unfold Flow.Apart at h
    linarith only [h,hp i,hp j,hu,F.period_pos]
  · unfold Flow.Within at h
    linarith only [h,hp i,hh j,hs j,hd]
  unfold Flow.Within at h
  rw [Flow.radius_flip] at h
  linarith only [h,hp j,hh i,hs i,hd]

theorem span (hA : 1 ≤ F.protect) (p q : Cut.Atom (Contact.form τ))
    (hp : Allowed p) (hq : Allowed q) :
    radius (loc F.ratio.val (scene τ) p - loc F.ratio.val (scene τ) q) ≤ 8*F.period := by
  obtain ⟨i,_,hi,hi'⟩ := Geometry.item τ p hp
  obtain ⟨j,_,hj,hj'⟩ := Geometry.item τ q hq
  let y := loc F.ratio.val (scene τ)
  change radius (y p - y q) ≤ _
  rw [radius_distance_comm (loc _ _ q) _] at hj'
  have ht := spread (τ := τ) hA i j
  dsimp only at ht
  linarith only [hi,hi',hj,hj',ht,
    radius_triangle (y p) (τ.val.val.2 i).center (y q),
    radius_triangle (τ.val.val.2 i).center (τ.val.val.2 j).center (y q)]

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
