module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Place

/-! The common lattice shift is taken before rounding. Each letter
retains its own reference length and color. This also applies to
the temporary letters introduced at walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset
open WordJet (Direction)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Contact (marks Words)
open Survey (Index)
open scoped Classical

variable {κ Ω : Type} {F : Frame κ} {t : F.Tone} {u : Words t} {ε : ℝ} {j : ℕ}

def lattice (d : Spacing) (z : Point 2) (a : Leg) : Signal.Mark :=
  (Collision.cell d (a.1-z),⌊a.2.1.val / d.val⌋₊,a.2.2)

def origin (t : F.Tone) := Signal.shift F.ratio.val (scene t)

def lettersAt (b : Book κ) (t : F.Tone) := b.labels F.ratio (scene t)

def original (b : Book κ) (t : F.Tone) (u : Words t) : Space Direction :=
  (u.map (token Direction ∘ lettersAt b t)).prod

theorem lattice_eq (b : Book κ) (j : ℕ) (t : F.Tone) (a : Cut.Atom (Contact.form t))
    (ha : Allowed a) :
    lattice (Signal.step F j) (origin t) (lettersAt b t a) =
      Short.mark b.unit (Signal.step F j) F.period F.ratio.val (scene t) a := by
  rw [Short.mark_eq _ _ t _ ha,lattice,lettersAt,Book.labels,Cut.label_loc,Cut.label_color]
  rfl

theorem original_eq (b : Book κ) (hu : Ready ε t j u)
    (M : Signal.Mark → Ω → Direction) (V : Leg → Ω → Direction)
    (hV : ∀ a ∈ u, V (lettersAt b t a) = M (lattice (Signal.step F j) (origin t) (lettersAt b t a))) :
    place V (original b t u) = ∏ i : Index (marks b t j u), M ((marks b t j u).get i) := by
  rw [original,map_multiset_prod,Multiset.map_map]
  symm
  rw [← List.prod_ofFn,← Function.comp_def M (marks b t j u).get,← List.map_ofFn,
    List.ofFn_get,marks,Short.code,
    List.map_map,← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,place_token,hV a ha,
    lattice_eq b _ _ _ (hu.safe.allowed a ha)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
