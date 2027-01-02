module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Read

/-! Each nonempty word has the value of its normalized contact program with the measured reader. An empty family contributes precisely the mass of the finite law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

open Flow.Mark (Leg Space)
open Flow.Slot (shrinkBy)
open Reconcile.Endpoint (measured read)
open Location (assign known)
variable [DecidableEq κ] {d a : Spacing} {l : ℕ}

local notation "S" => h.system Q f g
local notation "Y" => Fin F.ends.count
local notation "P" => Endpoint.length F

theorem contact (hf : Fit F) (he : F.ends = b.ends) (hi : i+l ≤ n)
    (ha : d * Relay.Layout.level F.ratio r i = a) (other : Multiset Network.Flow.Mark.Leg → Direction) (u v : Y)
    {t : F.Tone} (ht : t.val.val = shrinkBy a (F.bridge u v l)) :
    (Contact.code b t).finish C (Contact.fill b t (Dynamic.physical b (reader h Q f d other) t)) =
      raw h Q f g i l u v := by
  rw [Dynamic.finish,ht]
  exact opened h Q f g hf he hi ha other u v

open Flow.Mark (word)

private theorem vacant {w : Flow.Family} {L : Space Direction →ₗ[Direction] Direction}
    (hf : Fit F) (hl : Legal F.protect F.ratio.val w.2) (hw : w.1 = 0) :
    Dynamic.state b L (Dynamic.dual b L) F w = 1 := by
  let : IsEmpty (Fin w.1) := by rw [hw]; infer_instance
  have hp : Plain w := fun i => isEmptyElim i
  have hv := Dynamic.evaluates b L (Dynamic.dual b L) hf hl
  have ht := Flow.Mark.Tree.evaluates_plain (J := Direction)
    (R := Dynamic.rule b L (Dynamic.dual b L) F.ratio) hf.one F.ratio_ge hp hl
    (fun z => by rw [Dynamic.rule,mul_one])
  rw [hv.unique ht hf.one F.ratio_ge,Flow.Mark.word,prod_of_isEmpty]

theorem empty (hf : Fit F) (he : F.ends = b.ends) (hi : i+l ≤ n)
    (u v : Y) (hu : (F.bridge u v l).1 = 0) :
    raw h Q f g i l u v = Q.law 1 := by
  let d := Frame.unit.2
  let a := d * Relay.Layout.level F.ratio r i
  have hl : Legal F.protect F.ratio.val (shrinkBy a (F.bridge u v l)).2 :=
    (legal_scale _ _).mpr (Book.legal_bridge hf u v l)
  rw [← opened h Q f g hf he hi (show d * Relay.Layout.level F.ratio r i = a from rfl)
    (fun _ => 0) u v,vacant hf hl hu]
  have hx := exact_reader h Q f d (fun _ => 0) 0
    ⟨by rw [Multiset.card_zero]; exact Nat.zero_le _,by simp⟩
  simp only [Multiset.map_zero,Multiset.prod_zero] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Ladder
end
