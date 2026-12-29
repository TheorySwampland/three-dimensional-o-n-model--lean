module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Bridge.Definition

/-! A shell test is visible from the grouped outer letters. The site
decoder works at the two faces of the shell as well as in its interior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal
open Recovery.Layer.Band.Tree (combine outer)

variable {A : Type} {n j N r : ℕ}

theorem window_mono [MeasurableSpace A] (h : n ≤ j) : windowInfo A n ≤ windowInfo A j := by
  have he : Measurable (Tree.extract (B := A) h) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact (he.comp (comap_measurable (Tree.word j (Prod.snd (α := Site → A))))).comap_le

variable [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {q : Letters A}
    {K : Channel (width r) A} {hk : K.push q = q}

private def readShell (n N r : ℕ) (z : ↥(outer n N) → Word A r) :
    ↥(box (combine N r) \ box (combine n r)) → A := fun i =>
  let x : ↥(box (combine N r)) := ⟨i.val,(mem_sdiff.mp i.property).1⟩
  let d := (Tree.grid N r).symm x
  z ⟨d.1.val,mem_sdiff.mpr ⟨d.1.property,
    fun h => (mem_sdiff.mp i.property).2 (Tree.index_iff.mp h)⟩⟩ d.2

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem readShell_eq (n N r : ℕ) (f : Site → A) :
    readShell n N r (Tree.extra n (Separation.history r N f)) =
      (box (combine N r) \ box (combine n r)).restrict f := by
  funext i
  let x : ↥(box (combine N r)) := ⟨i.val,(mem_sdiff.mp i.property).1⟩
  change f ((Tree.grid N r) ((Tree.grid N r).symm x)).val = f x.val
  rw [Equiv.apply_symm_apply]

theorem visible (hc : Mixing.Interior K) (_hn : n ≤ j) (_hj : j ≤ N)
    {g : regular hk} (hg : Supported (box (combine N r) \ box (combine n r)) g) :
    AEStronglyMeasurable[MeasurableSpace.comap (extended r n j N) inferInstance]
      (⇑g.val ∘ Prod.fst) (paired hc q) := by
  obtain ⟨a,ha⟩ := hg.word
  have he := (first hc q).quasiMeasurePreserving.ae_eq_comp ha
  have hm : Measurable (a ∘ readShell (A := A) n N r) := measurable_of_finite _
  have ht := hm.comp (comap_measurable (m := inferInstance) (extended (H := A) (A := A) r n j N)).snd
  refine ht.aestronglyMeasurable.congr (he.trans (.of_forall fun z => ?_)).symm
  exact congrArg a (readShell_eq n N r z.1).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
