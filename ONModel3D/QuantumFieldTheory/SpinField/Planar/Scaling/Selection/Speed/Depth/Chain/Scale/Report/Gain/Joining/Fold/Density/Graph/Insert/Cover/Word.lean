module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Old
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Region

/-! A ready subword stays ready at the original depth. Separate
the positions close to the insertion from the remaining old word
by the occurrences in the actual contact list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Network.Flow
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Allowed)
open QFTInfra.Foundation (Point radius)
open Limb (lettersAt)
open Contact (Words)
open Graph.Measure (Mixed Old)
open Lag.Puncture
open scoped Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone} {b : Book κ} {u : Words t}
    {ε d : ℝ} {j P : ℕ} {z : Point 2}

theorem subword (hu : Ready ε t j u) {s : Finset (Cut.Atom (Contact.form t))}
    (hs : s ⊆ u.toFinset) : Ready ε t j s.val := by
  have hm (i) (hi : i ∈ s.val) : i ∈ u := Multiset.mem_toFinset.mp (hs hi)
  exact ⟨⟨fun i hi => hu.safe.allowed i (hm i hi),s.nodup,
    fun i hi l hl => hu.safe.apart i (hm i hi) l (hm l hl)⟩,
    (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans hu.length),
    fun i hi => hu.units i (hm i hi),
    fun i hi l hl => hu.positions i (hm i hi) l (hm l hl)⟩

def near (b : Book κ) (u : Words t) (z : Point 2) (d : ℝ) :=
  u.toFinset.filter fun i => ¬ d < radius ((lettersAt b t i).1 - z)

theorem mixed (hu : Ready ε t j u) (hc : (near b u z d).card ≤ P) :
    Mixed (Old b t ε j z d) P (u.map (lettersAt b t)) := by
  let f := lettersAt b t
  let good := fun i => d < radius ((f i).1-z)
  let s := u.toFinset.filter good
  have hs : Old b t ε j z d (s.val.map f) :=
    Measure.old_word (subword hu (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨_,_,Or.inl hs,show ((near b u z d).val.map f).card ≤ P from
    (Multiset.card_map ..).trans_le hc,?_⟩
  have he : u.toFinset.val = u := Multiset.dedup_eq_self.mpr hu.safe.nodup
  exact (congrArg (Multiset.map f) he.symm).trans (Measure.partition u.toFinset good f)

theorem far (hu : Ready ε t j u) {r : ℝ} (hd : d < r)
    (hr : ∀ i, r ≤ radius (z - Tile.center u i)) (b : Book κ) (P : ℕ) :
    Mixed (Old b t ε j z d) P (u.map (lettersAt b t)) := by
  refine Measure.Mixed.initial (Measure.old_word hu ?_) P
  intro i hi
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hi)
  rw [radius_flip,lettersAt,Book.labels,Cut.label_loc]
  exact hd.trans_le (hr l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
