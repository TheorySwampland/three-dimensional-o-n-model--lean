module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Lattice

/-! Place the contribution of each mark on the half opposite its template
and replace all untouched branches by the printed state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)


open Flow.Joint.Density (wing)
open Motor (capped)

variable {Y : Family → J}
    (hy : b.Printed L D F Y) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) {m : ℕ} (hm : IsMark w m)

local notation "s₀" => markSphere F.ratio w m
local notation "f₀" => (fun k i => capped F k i (wing F w m k))
local notation "z₀" => (fun k i => Y (f₀ k i))

include hf he hy hp hw hm in
theorem seam_mark :
    (R₁).edge (R w) (s₀) =
      ∑ q : P, (-(z₀ true q.1 * C q * (if hit y (s₀) = !false then Z (f₀ false q.2) else 0)) +
        -(z₀ false q.2 * C q * (if hit y (s₀) = !true then Z (f₀ true q.1) else 0)) +
        z₀ true q.1 * z₀ false q.2 * clamp F D₁ q) := by
  obtain ⟨i,hi⟩ := cut_at hf hw.legal hm
  have hl (j) : L (R (down F w (s₀) j)).base = Y (f₀ true j) := by
    have h' := hi.proper_left hw.tuned hf hp j
    exact Insertion.Tree.Route.base_printed b L H D D₁ y hy hf h'.legal h'.tuned
  have hr (j) : L (R (up F w (s₀) j)).base = Y (f₀ false j) := by
    have h' := hi.proper_right hw.tuned hf hp j
    exact Insertion.Tree.Route.base_printed b L H D D₁ y hy hf h'.legal h'.tuned
  rw [seam_read b L H D y D₁ hf hi he]
  simp only [hl,hr,sum_add_distrib,sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun q _ => by ac_rfl)
  cases ht : hit y (s₀)
  · simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,mul_zero,
      sum_const_zero,neg_zero,zero_add]
    refine congrArg Neg.neg (sum_congr rfl fun q _ => ?_)
    change C q * Z (f₀ true q.1) * Y (f₀ false q.2) = _
    ac_rfl
  simp only [Bool.not_false,Bool.not_true,Bool.true_eq_false,ite_false,ite_true,mul_zero,
    sum_const_zero,neg_zero,add_zero]
  refine congrArg Neg.neg (sum_congr rfl fun q _ => ?_)
  change C q * Y (f₀ true q.1) * Z (f₀ false q.2) = _
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
