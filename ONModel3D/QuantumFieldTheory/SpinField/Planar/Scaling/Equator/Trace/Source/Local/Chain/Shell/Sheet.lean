module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Budget

/-! Refreshing the height field changes exactly the ordinary
observations. All selected external reports remain fixed, including
the case of an empty magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

namespace Shell

open Response
open Selection.Observation.Estimate.Discrete.Change

open Height.Distance (Profile)
open scoped Classical

variable {I : Type} [Fintype I] {N : Nets} {Q h M : ℝ} {b : Bool}
    {m n r : ℕ} {w : Nets.Sample}

def ordinary (e : I ↪ Index N Q m) : Finset I :=
  Finset.univ.filter fun i => ∃ j, e i = .inl j

theorem mem_ordinary (e : I ↪ Index N Q m) (i : I) :
    i ∈ ordinary e ↔ ∃ j, e i = .inl j := by
  simp only [ordinary, Finset.mem_filter, Finset.mem_univ, true_and]

def label (b : Bool) (e : I ↪ Index N Q m) (i : I) : Nets.Label :=
  (b, Sum.elim (fun j : Grid.Net.Index N.k Q => j.val) (fun _ => 0) (e i))

omit [Fintype I] in
theorem label_inl (b : Bool) (e : I ↪ Index N Q m) {i : I} {j : Grid.Net.Index N.k Q}
    (he : e i = .inl j) : label b e i = (b,j.val) := by
  rw [label, he]
  rfl

theorem distinct (b : Bool) (e : I ↪ Index N Q m) :
    Set.InjOn (label b e) (ordinary e : Set I) := by
  intro i hi j hj he
  obtain ⟨k,hk⟩ := (mem_ordinary e i).mp hi
  obtain ⟨l,hl⟩ := (mem_ordinary e j).mp hj
  rw [label_inl b e hk, label_inl b e hl] at he
  exact e.injective (hk.trans ((congrArg Sum.inl
    (show k = l from Subtype.ext (congrArg Prod.snd he))).trans hl.symm))

theorem few (e : I ↪ Index N Q m) : Fintype.card I ≤ (ordinary e).card + m := by
  let g : Fin m ↪ Index N Q m := ⟨Sum.inr, Sum.inr_injective⟩
  have hc : ((ordinary e)ᶜ).card ≤ (Finset.univ.map g).card := by
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro i hi
    rw [Finset.mem_coe, Finset.mem_map]
    rcases he : e i with j|j
    · exact False.elim ((Finset.mem_compl.mp hi) ((mem_ordinary e i).mpr ⟨j,he⟩))
    · exact ⟨j, Finset.mem_univ j, rfl⟩
  rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  omega

def sheet (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (w : Nets.Sample)
    (b : Bool) (e : I ↪ Index N Q m) (T : Grid.Table (Index N Q m))
    (x : Profile) (j : I × Fin 2) : Observable :=
  if j.1 ∈ ordinary e then Mesh.Root.Block.kept N W ν r w b (label b e) (ordinary e) x j
  else T.signal (e j.1,j.2)

theorem measurable_sheet (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (w : Nets.Sample)
    (b : Bool) (e : I ↪ Index N Q m) {T : Grid.Table (Index N Q m)}
    (ht : ∀ j, Measurable (T.signal j)) (j : I × Fin 2) :
    Measurable fun p : Profile × SpinConfiguration 2 => sheet N W ν r w b e T p.1 j p.2 := by
  by_cases h : j.1 ∈ ordinary e
  · simp only [sheet, ite_eq_left h]
    exact Mesh.Root.Block.measurable_kept N W ν r w b (label b e) (ordinary e) j
  · simp only [sheet, ite_eq_right h]
    exact (ht _).comp measurable_snd

theorem refresh_pos (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window)
    (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h Q : ℝ)
    (x : Fin m → Point 2) (η : Height.Label) :
    (table N b (Nets.replaceHeight b w η) W ν z n h Q x).pos =
      (table N b w W ν z n h Q x).pos := by
  funext j
  rcases j with i|i
  · simp only [table, extend, Response.Root.ordinary, Sum.elim_inl, N.point_replaceHeight]
  · rfl

theorem refresh (hr : Annulus.Room N b w Q r) (W : Grid.Window) (ν : Grid.Law)
    (z : Spacing → Spacing) (n : ℕ) (h : ℝ) (x : Fin m → Point 2)
    (e : I ↪ Index N Q m) (η : Height.Label) :
    let T := table N b w W ν z n h Q x
    let U := table N b (Nets.replaceHeight b w η) W ν z n h Q x
    sheet N W ν r w b e T (Height.level N.k N.D η) =
      fun j => U.signal (e j.1,j.2) := by
  intro T U
  funext j
  rcases he : e j.1 with i|i
  · have hi := (mem_ordinary e j.1).mpr ⟨i,he⟩
    rw [sheet, ite_eq_left hi, Mesh.Root.Block.kept, ite_eq_left hi, label_inl b e he]
    simp only [U, table, extend, Sum.elim_inl, Response.Root.ordinary, Response.Root.channel,
      N.point_replaceHeight, N.height_replaceHeight, Nets.rotation_replaceHeight, Nets.varying,
      ↓reduceIte]
    exact Annulus.channel_full W ν N.hk (N.length_four b) (hr i) _ _ _ _
  · have hi : j.1 ∉ ordinary e := by
      simp only [mem_ordinary, he, reduceCtorEq, not_false_eq_true, exists_false]
    rw [sheet, ite_eq_right hi, he]
    rfl

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
