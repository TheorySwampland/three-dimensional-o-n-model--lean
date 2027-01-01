module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The first obstructing mark gives the scalar opening equation of the insertion motor. -/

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

open Letter.Period Joint.Density
open Mark (Trace)
open Insertion.Tree.Route (base_printed)

variable (K : Point 2 → Space J →ₗ[J] J)
    {o : F.Tables} {r : ℕ}
    {η : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient Z M) J}
    {A : F.Quantity o (Fin F.ends.count × Fin F.ends.count)}
    (he : F.ends = b.ends)
    (hz : b.Printed L D F (π ∘ (Trace.jet Z M).diagram o η x))
    (ha : ∀ q, π (read o η x Z M A q) = clamp F (Book.entry D) q)

include hf he hz ha

theorem closes : Closes η x Z M π (scaled b L D D₁ K F) A := by
  rintro n ⟨v,p⟩ _ h k hk
  obtain ⟨j,hj⟩ := cut_at hf h.proper.legal h.mark
  let g := F.gate (tag (v,p))
  have hc : Cut F.protect F.ratio.val v g (Nat.unpair (firstMark F.protect F.ratio (v,p))).2 j := hj
  have ht : hit p.1 g = k := by
    cases k
    · exact decide_eq_false_iff_not.mpr hk
    exact decide_eq_true_eq.mpr hk
  have hd i k := base_printed b L (K p.1) D D₁ p.1 hz hf (h.closed i k).legal (h.closed i k).tuned
  unfold scaled intensity
  rw [opening b L (K p.1) D p.1 D₁ hf hc he,ht,smul_sub,smul_sum]
  refine congrArg (fun z : J => p.2.val^3 • root b L (K p.1) D p.1 D₁
    (F := F) (F.dropped (tag (v,p))).1 - z) (sum_congr rfl fun q _ => ?_)
  rw [ha,mul_smul_comm]
  have hu := hd q.2 false
  have hl := hd q.1 true
  change L (sample b L (K p.1) D D₁ p.1 F (up F v g q.2)).base = _ at hu
  change L (sample b L (K p.1) D D₁ p.1 F (down F v g q.1)).base = _ at hl
  cases k
  · rw [ite_eq_right Bool.false_ne_true,← mul_assoc,hl]
    rfl
  rw [ite_eq_left (rfl : true = true),mul_comm (root ..),← mul_assoc,hu]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
