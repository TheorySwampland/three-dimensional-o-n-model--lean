module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Context
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The extra sensor aperture and a larger starting threshold are chosen
once for a book, before selecting any tone or retained position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)
variable {N B g d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)}
local notation "W" => box (Survey.extentBox m j)

open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Spaced Margin apart_points)
open Stress.Insertion.Radial (Word)
variable {ε : ℝ}

open Filter
open scoped Topology

theorem branch_count (t : F.Tone) : Fintype.card (Branch (Contact.form t)) = t.val.val.1 := by
  simp only [Branch,Fintype.card_sum,Diagram.Leg,Diagram.Chain,Fintype.card_fin]
  exact Flow.endpoints_form _

theorem threshold [Fintype κ] (hN : 1 ≤ N) (hm : F.period = (width m:ℝ))
    (hc : Meet.Mixing.Interior K) (hb : book.unit.val ≤ 1)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hg : 64 ≤ R.val*F.protect) (hR : R.val ≤ 1/4) (hi : book.hi ≤ R.val/16)
    (hρ : 64*ρ.val ≤ R.val) (he : Margin ε book.inner book.outer) (hs : 2*ρ.val ≤ ε) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      Context K N R ρ book t j ε := by
  obtain ⟨D,hD,hd⟩ := Layout.schedule hN hm (by linarith only [hR] : R.val ≤ 1)
    (by linarith only [hρ,hR] : ρ.val ≤ 1) hb
  let P (j : ℕ) := (∀ z, ∀ w : (book.inner z).support, w.val.val.length ≤ j) ∧
      ∀ z, ∀ w : (book.outer z).support, w.val.val.length ≤ j
  have hp : ∀ᶠ j in atTop, P j :=
    (eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _).and
      (eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _)
  obtain ⟨C,hC,ht⟩ := Contact.enlarge (F := F)
    ((eventually_ge_atTop (25*width m)).and hp) hD
  refine ⟨C,hD.trans hC,fun t j hj => ?_⟩
  obtain ⟨hu,h₁,h₂⟩ := ht t j hj
  refine ⟨hd t j ((Layer.later (F.size_nonneg t) hC).trans hj),hc,hb,hB,hA,hg,hR,hi,hρ,
    he,hs,hu,?_,h₁,h₂⟩
  rw [branch_count]
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Contact.endpoints t).trans ((le_add_of_nonneg_left zero_le_one).trans
    ((le_mul_of_one_le_left (add_nonneg zero_le_one (F.size_nonneg t)) (hD.trans hC)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj))))

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
