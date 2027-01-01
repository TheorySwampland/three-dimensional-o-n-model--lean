module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read one record or a typed product of pairwise disjoint records. -/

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

structure Single (K : Channel (width m) A) (n b : ℕ) (S : Finset Site)
    (D : Set Site) (r : Ring) : Prop where
  depth : r.1+1 ≤ n
  card : r.2.card ≤ b
  within : support K r ⊆ S
  localize : ↑(support K r) ⊆ D

namespace Single

variable {r : Ring}

def bundle (h : Single K n b S D r) : Bundle K n b D (sample K r h.within) where
  ι := Unit
  item _ := r
  depth _ := h.depth
  card := by simpa using h.card
  within _ := h.within
  localize _ := h.localize
  separate := fun i l hn => (hn (Subsingleton.elim i l)).elim
  index := (Equiv.funUnique Unit (Output A r)).symm
  product x y := by simp

theorem mono (h : Single K n b S D r) (hd : D ⊆ E) (hb : b ≤ c) :
    Single K n c S E r :=
  ⟨h.depth,h.card.trans hb,h.within,h.localize.trans hd⟩

end Single

structure Family (K : Channel (width m) A) (n b : ℕ) (S : Finset Site)
    (D : Set Site) (f : ι → Ring) : Prop where
  item : ∀ i, Single K n b S D (f i)
  apart : Pairwise fun i l => Disjoint (support K (f i)) (support K (f l))

namespace Family

variable {f : ι → Ring}

def read (h : Family K n b S D f) : Kernel (↥S → A) (∀ i, Output A (f i)) :=
  Kernel.independent (fun i => sample K (f i) (h.item i).within)

def bundle (h : Family K n b S D f) (hc : Fintype.card ι * b ≤ c) : Bundle K n c D h.read where
  ι := ι
  item := f
  depth i := (h.item i).depth
  card := by
    refine (sum_le_sum (fun i _ => (h.item i).card)).trans ?_
    simpa using hc
  within i := (h.item i).within
  localize i := (h.item i).localize
  separate := h.apart
  index := Equiv.refl _
  product _ _ := rfl

end Family

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
