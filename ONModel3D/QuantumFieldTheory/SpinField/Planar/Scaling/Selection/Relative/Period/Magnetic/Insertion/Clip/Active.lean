module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
import Mathlib.Tactic.Abel

/-! Linear clipping and a local subtraction commute with reading the marked root. The auxiliary inverse variation is immaterial at the root. -/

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

open Insertion.Tree.Route.Remote (count_left count_right count_drop)

variable [AddCommMonoid T] {f : Mark.Leg → T} (h : At F N y f) (s t : T → J)
    (hH : ∀ v : Family, Proper F v → Plain v →
      H' (word J v) = s (score f v) * H (word J v) + t (score f v) * L (word J v))

include hf he hp h hH in
theorem active (hw : Proper F w) :
    R₂ w = s (score f w) * R₁ w + t (score f w) * B w := by
  induction w using (measure (fun v : Family => count v.2)).wf.induction with
  | h w ih =>
    by_cases hv : Plain w
    · rw [Chain.root_plain b L H' D y D₂ hf hv hw.legal,
        Chain.root_plain b L H D y D₁ hf hv hw.legal,hH w hw hv]
      dsimp only
      rw [b.plain L D hf hw.legal hv]
    obtain ⟨i,g,hc⟩ := any_cut hf hw hv
    have hd := ih _ (count_drop hc) (hc.proper_drop hw.tuned)
    rw [score_drop f hc] at hd
    rw [split_root b L H' D D₂ hf he hp hw hc,
      split_root b L H D D₁ hf he hp hw hc,split_base b L D hf he hp hw hc]
    refine combine _ _ _ _ _ _ _ _ _ hd (fun p => ?_)
    cases hh : hit y g
    · have hu := ih (up F w g p.2) (count_right hc _) (hc.proper_right hw.tuned hf hp _)
      rw [(false_side hf hc h hh p.2).1] at hu
      simp only [Bool.false_eq_true,ite_false,hu,mul_add]
      exact congrArg₂ (· + ·) (mul_left_comm ..) (mul_left_comm ..)
    have hu := ih (down F w g p.1) (count_left hc _) (hc.proper_left hw.tuned hf hp _)
    rw [(true_side hf hc h hh p.1).1] at hu
    simp only [ite_true,hu,add_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
