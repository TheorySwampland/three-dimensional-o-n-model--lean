module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Cover.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Retain

/-! Count the additional letters in the original physical word
itself. This requires no shift, rescaling, or new readiness
threshold for a normalized diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Network.Flow
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Allowed scene)
open QFTInfra.Foundation (Point radius)
open Limb (lettersAt)
open Contact (Words)
open Graph.Measure (Capacity Mixed Old)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone} {b : Book κ} {u : Words t}
    {ε d : ℝ} {j K P : ℕ} {q : Sphere} {τ : Spacing}

def Large (b : Book κ) (t : F.Tone) (q : Sphere) (d : ℝ) : Prop :=
  ∀ i : Cut.Atom (Contact.form t), Allowed i →
    radius ((lettersAt b t i).1-q.1) ≤ d → q.2.val ≤ Measure.scale t i

theorem thick (hf : 4 ≤ F.protect) (hd : d ≤ q.2.val)
    (ht : ∀ l, Room.thick F.protect q (t.val.val.2 l)) (b : Book κ) : Large b t q d := by
  intro i hi hx
  obtain ⟨l,hl⟩ := Measure.appears (t := t) b hi
  exact hl.thick hf (ht l) (hx.trans hd)

theorem count (hε : 0 ≤ ε) (hc : Capacity ε K) (hd : d ≤ q.2.val) (h : Large b t q d)
    (hu : Ready ε t j u) : (near b u q.1 d).card ≤ K := by
  let f := fun i => (lettersAt b t i).1
  have hm (i) (hi : i ∈ near b u q.1 d) : i ∈ u ∧ radius (f i-q.1) ≤ d :=
    ⟨Multiset.mem_toFinset.mp (mem_filter.mp hi).1,le_of_not_gt (mem_filter.mp hi).2⟩
  refine hc _ f q.1 q.2.val q.2.property (fun i hi => (hm i hi).2.trans hd) ?_
  intro i hi l hl hne
  have hx := h i (hu.safe.allowed i (hm i hi).1) (hm i hi).2
  have hz := hu.safe.apart i (hm i hi).1 l (hm l hl).1 hne
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) l).le)) hε) ?_
  unfold f lettersAt Book.labels
  rw [Cut.label_loc,Cut.label_loc]
  exact hz

theorem covered (hf : 4 ≤ F.protect) (hε : 0 ≤ ε) (hc : Capacity ε K) (hk : K ≤ P)
    (hd : d ≤ q.2.val) (he : Room.Entry F.protect F.ratio.val q τ t.val.val)
    (b : Book κ) (hu : Ready ε t j u) :
    Mixed (Old b t ε j q.1 d) P (u.map (lettersAt b t)) :=
  mixed hu ((count hε hc hd (thick hf hd he.thick b) hu).trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
