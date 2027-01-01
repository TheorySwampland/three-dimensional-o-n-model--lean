module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
import Mathlib.Tactic.Abel

/-! The active root at one opening is a linear expression in the deletion and active capped readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Insertion.Chain (up down root opening clamp bypass_read any_cut)
open Insertion.Tree.Route (sample base_eq)
variable {J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L H H' : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (D₁ D₂ : Matrix κ κ J)
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) (hc : Cut F.protect F.ratio.val w g n a)
local notation "B" => (fun w => L (b.state L D F w))
local notation "R₁" => root b L H D y D₁ (F := F)
local notation "R₂" => root b L H' D y D₂ (F := F)
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "C" => clamp F (Book.entry D)
local notation "U" => unmark F.ratio.val F.ratio.property g w

include hf he hp hw hc in
theorem split_root :
    R₁ w = R₁ U - ∑ p : P, C p *
      (if hit y g then R₁ (down F w g p.1) * B (up F w g p.2)
        else B (down F w g p.1) * R₁ (up F w g p.2)) := by
  rw [opening b L H D y D₁ hf hc he]
  refine congrArg₂ (fun z v : J => z-v) rfl (sum_congr rfl fun p _ => ?_)
  rw [base_eq b L H D D₁ y hf (w := up F w g p.2) (hc.proper_right hw.tuned hf hp p.2).legal,
    base_eq b L H D D₁ y hf (w := down F w g p.1) (hc.proper_left hw.tuned hf hp p.1).legal]

include hf he hp hw hc in
theorem split_base :
    B w = B U - ∑ p : P, C p * (B (down F w g p.1) * B (up F w g p.2)) := by
  dsimp only
  rw [← base_eq b L L D 0 0 hf hw.legal,
    bypass_read b L L D 0 0 hf hc he,base_eq b L L D 0 0 hf (hc.proper_drop hw.tuned).legal]
  refine congrArg₂ (fun z v : J => z-v) rfl (sum_congr rfl fun p _ => ?_)
  rw [base_eq b L L D 0 0 hf (w := up F w g p.2) (hc.proper_right hw.tuned hf hp p.2).legal,
    base_eq b L L D 0 0 hf (w := down F w g p.1) (hc.proper_left hw.tuned hf hp p.1).legal,mul_assoc]

omit [Algebra ℝ J] [Fintype κ] in
theorem combine {ι : Type} [Fintype ι]
    (s t x y z : J) (a h k r : ι → J)
    (hz : z = s*x + t*y) (hr : ∀ i, r i = s*h i + t*k i) :
    z - ∑ i, a i * r i =
      s * (x - ∑ i, a i * h i) + t * (y - ∑ i, a i * k i) := by
  rw [hz,mul_sub,mul_sub,mul_sum,mul_sum,← add_sub_add_comm,← sum_add_distrib]
  refine congrArg (fun v : J => s*x + t*y - v) (sum_congr rfl fun i _ => ?_)
  rw [hr,mul_add,mul_left_comm _ s,mul_left_comm _ t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
