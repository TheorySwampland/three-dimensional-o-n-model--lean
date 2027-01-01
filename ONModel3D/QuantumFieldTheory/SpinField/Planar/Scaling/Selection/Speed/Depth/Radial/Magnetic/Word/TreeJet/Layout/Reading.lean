module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize the thick survey on the same ordered list as the original
ordinary word. Each old observation is on the hidden side of its new
ring, and the new fields of distinct legs are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Magnetic.Word.Geometry (Ready)
open Contact (Words marks)
open Survey (Index legRegion)
open Target (atom atom_mem)
variable {w : Words t} {ε : ℝ}
local notation "W" => marks b t j w
local notation "Y" => sensor m N ρ j

theorem located (hw : Ready ε t j w) (l : Index W) :
    (W).get l = point b t j (atom w l) := by
  rw [point,Short.mark_eq _ _ _ _ (hw.safe.allowed _ (atom_mem l)),Short.size_eq]
  exact Target.at_index hw l

namespace Schedule

variable (h : Schedule m N R ρ b t j) (hw : Ready ε t j w)

include h hw

theorem indexed (l : Index W) :
    Placed m N j (diameter ρ ((W).get l)) ((W).get l).1 := by
  rw [located hw]
  exact h.leg _ (hw.safe.allowed _ (atom_mem l))

theorem separate (hρ : 2*ρ.val ≤ ε) (hb : b.unit.val ≤ 1)
    {l n : Index W} (hne : l ≠ n) :
    Disjoint (field m N ρ j ((W).get l)) (field m N ρ j ((W).get n)) := by
  have hn : w.toList.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hw.safe.nodup)
  have hv : atom w l ≠ atom w n := fun he =>
    hne ((Target.numbering b j w).injective (hn.get_inj_iff.mp he))
  have hl := hw.safe.allowed _ (atom_mem l)
  have hr := hw.safe.allowed _ (atom_mem n)
  rw [located hw,located hw]
  exact field_apart hl hr (h.leg _ hl).room (h.leg _ hr).room
    (hw.safe.apart _ (atom_mem l) _ (atom_mem n) hv) hb hρ

theorem hidden (hc : Meet.Mixing.Interior K) (hg : 32 ≤ g * ρ.val)
    (hp : Contact.Parcel m g k j K W) (l : Index W) :
    legRegion K (Survey.shell m g (thickness 4 j)) ((W).get l) ⊆
      central m N ρ j ((W).get l) :=
  surround (h.indexed hw l).room hc hg (hp.gaps.2.2.2 l).1

omit h hw in
theorem observed (hc : Meet.Mixing.Interior K) (l : Index W) :
    legRegion K Y ((W).get l) ⊆ field m N ρ j ((W).get l) := by
  intro y hy
  exact (inputs_sides hc (show y ∈ inputs K (j^N) (diameter ρ ((W).get l))
    ((W).get l).1 from hy)).1

end Schedule

namespace Schedule

variable (h : Schedule m N R ρ b t j) (hw : Ready ε t j w)
include h hw

theorem remote (hc : Meet.Mixing.Interior K) (hρ : 2*ρ.val ≤ ε) (hb : b.unit.val ≤ 1)
    {l n : Index W} (hne : l ≠ n) :
    Disjoint (legRegion K Y ((W).get l)) (field m N ρ j ((W).get n)) :=
  (h.separate hw hρ hb hne).mono_left (observed hc l)

theorem pairwise (hc : Meet.Mixing.Interior K) (hρ : 2*ρ.val ≤ ε) (hb : b.unit.val ≤ 1)
    {l n : Index W} (hne : l ≠ n) :
    Disjoint (legRegion K Y ((W).get l)) (legRegion K Y ((W).get n)) :=
  (h.remote hw hc hρ hb hne).mono_right (observed hc n)

theorem enclosed (hc : Meet.Mixing.Interior K) :
    Survey.sites K Y W ⊆ box (Survey.extentBox m j) := by
  intro y hy
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hy
  have hi := h.indexed hw l
  have ha : ((W).get l).2.1 ≤ Survey.extentBox m j := by
    rw [located hw]
    exact (h.original _ (hw.safe.allowed _ (atom_mem l))).trans
      (Nat.mul_le_mul_right _ (by omega))
  simp only [Survey.support,mem_insert] at hl
  rcases hl with rfl | rfl | rfl | hl
  · exact mem_box_norm.mpr (by simp)
  · rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
    intro v
    by_cases hv : v = 0
    · subst v
      simp [Survey.axis]
      omega
    simp [Survey.axis,Pi.single_eq_of_ne hv]
  · exact hi.window (show ((W).get l).1 ∈ outer m (j^N) (diameter ρ ((W).get l))
      ((W).get l).1 from (Block.mem_move_box _ _ _).mpr
        ((offset ..).trans (Nat.cast_le.mpr (Nat.le_add_left ..))))
  exact hi.within hc hl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
