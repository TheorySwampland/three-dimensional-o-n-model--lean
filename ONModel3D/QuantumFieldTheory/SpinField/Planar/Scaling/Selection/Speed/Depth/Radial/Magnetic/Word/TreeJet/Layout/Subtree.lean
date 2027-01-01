module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Pattern
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The envelopes are hereditary. In particular, any supported
observation in an off-path subtree misses the current full cover. -/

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

open Network.Diagram (first last size BranchInside)
open Network.Diagram.Forest (subtree children)
variable {v w : Branch (Contact.form t)}

namespace Schedule

variable (h : Schedule m N R ρ b t j) (hR : R.val ≤ 1) (hA : 32 ≤ F.protect)
    (hg : 64 ≤ R.val * F.protect) (hB : F.protect^2 < F.ratio.val)

include h hB hA in
theorem advance {l : ℕ} (hkl : k < l) (hl : l < (Contact.form t).2.2 i + 1) :
    cover m N R t j i k ⊆ core m N R t j i l := by
  have hb : 16 ≤ F.ratio.val := by nlinarith only [hB,hA]
  induction l with
  | zero => omega
  | succ l ih =>
    have hn := successor (h.mark i l (by omega)).room (h.mark i (l+1) hl).room hb
    rcases (Nat.le_of_lt_succ hkl).eq_or_lt with rfl | hh
    · exact hn
    exact (ih hh (by omega)).trans (nested.trans hn)

include h hR hA hg in
theorem hereditary (hw : w ∈ subtree F.protect F.ratio.val (scene t) univ v) :
    band t j w ⊆ band t j v := by
  rcases (Diagram.Forest.mem_subtree.mp hw).2 with rfl | hw'
  · exact Set.Subset.rfl
  cases v with
  | inl l =>
    have he := add_nonneg (show 0 ≤ radius (Diagram.center (scene t) (first w) -
        Diagram.center (scene t) (first (.inl l))) from Real.sqrt_nonneg _)
      (mul_nonneg (by linarith only [hA] : 0 ≤ F.protect)
        (Diagram.positive F.ratio.property (scene t) (last w)).le)
    exact (hw'.not_ge he).elim
  | inr i =>
    have hr := (h.mark i 0 (Nat.succ_pos _)).room
    exact (band_inside hr hA hg hw').trans (Set.Subset.trans (show
      ↑(core m N R t j i 0) ⊆ (cover m N R t j i 0 : Set Site) from nested)
      (band_cover hR (Nat.succ_pos _) hr))

include h hA hg hB in
theorem inner_child (hk : k < (Contact.form t).2.2 i + 1)
    (hv : v ∈ children F.protect F.ratio.val (scene t) univ (some (.inr i)))
    (hw : w ∈ subtree F.protect F.ratio.val (scene t) univ v) :
    band t j w ⊆ ↑(core m N R t j i k) := by
  have hi := child (h.mark i 0 (Nat.succ_pos _)).room hA hg hB hv hw
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hi
  exact fun _ hx => h.advance hA hB hp hk (nested (hi hx))

include h hR hA hg hB in
theorem outside_sibling (hx : Diagram.Valid F.protect F.ratio.val (scene t))
    {p : Option (Branch (Contact.form t))} {z : Branch (Contact.form t)}
    (hi : v ∈ children F.protect F.ratio.val (scene t) univ p)
    (hj : w ∈ children F.protect F.ratio.val (scene t) univ p) (hvw : v ≠ w)
    (hz : z ∈ subtree F.protect F.ratio.val (scene t) univ v)
    (hu : .inr i ∈ subtree F.protect F.ratio.val (scene t) univ w)
    (hk : k < (Contact.form t).2.2 i + 1) :
    Disjoint (band t j z) (cover m N R t j i k : Set Site) :=
  (sibling hx hA hB hi hj hvw).mono (h.hereditary hR hA hg hz)
    ((band_cover hR hk (h.mark i k hk).room).trans (h.hereditary hR hA hg hu))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
