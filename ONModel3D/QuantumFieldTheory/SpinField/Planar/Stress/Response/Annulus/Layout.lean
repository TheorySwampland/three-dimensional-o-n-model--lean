module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Table

/-! Report layouts and refreshed heights on one fixed frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



variable {I : Type} [Fintype I] {N : Nets} {L h : ℝ} {n : ℕ}
    {w : Nets.Sample} {b : Bool} {r : ℕ}

theorem Room.sheet_eq (hr : Room N b w L r) (W : Grid.Window) (ν : Grid.Law)
    (z : Spacing → Spacing) (n : ℕ) (h c : ℝ) (x y : Point 2)
    (e : I ↪ Index N L) (η : Height.Label) :
    let T := Root.markedTable N b w W ν z n h L c x y
    let U := Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y
    sheet N W ν r w b e T (Height.level N.k N.D η) =
      fun j => U.signal (e j.1,j.2) := by
  intro T U
  funext j
  rcases he : e j.1 with i|i
  · have hi := (mem_ordinary e j.1).mpr ⟨i,he⟩
    rw [sheet, ite_eq_left hi, Mesh.Root.Block.kept, ite_eq_left hi, label_inl b e he]
    simp only [U, Root.markedTable, Probe.extend, Sum.elim_inl, Root.ordinary, Root.channel,
      N.point_replaceHeight, N.height_replaceHeight, Nets.rotation_replaceHeight, Nets.varying,
      ↓reduceIte]
    exact channel_full W ν N.hk (N.length_four b) (hr i) _ _ _ _
  · have hi : j.1 ∉ ordinary e := by simp only [mem_ordinary, he, reduceCtorEq, not_false_eq_true,
      exists_false]
    rw [sheet, ite_eq_right hi, he]
    rfl

theorem room_exists (N : Nets) (b : Bool) (w : Nets.Sample) (L : ℝ) (c : Site) (R : ℝ) :
    ∃ r, Room N b w L r ∧ ∀ x : Site, ‖x-c‖ ≤ 40 * R → x ∈ box r := by
  let f (i : Grid.Net.Index N.k L) := Root.extent (N.length b) (N.point w (b,i.val))
  refine ⟨max (Finset.univ.sup f) ⌈40*R + ‖c‖⌉₊, fun i =>
    (Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_max_left _ _), ?_⟩
  intro x hx
  apply Cut.box_subset (le_max_right _ _)
  rw [mem_box_norm]
  exact (norm_le_norm_sub_add x c).trans ((add_le_add hx le_rfl).trans (Nat.le_ceil _))

def Complete (N : Nets) (b : Bool) (w : Nets.Sample) (e : I ↪ Index N L)
    (c : Site) (R : ℝ) : Prop :=
  ∀ i : Site, ‖N.point w (b,i)-Grid.embed c‖ ≤ 40*R + N.length b/2 →
    ∃ j q, e j = .inl q ∧ q.val = i

theorem Complete.full {e : I ↪ Index N L} {c : Site} {R : ℝ}
    (he : Complete N b w e c R) (r : ℕ) :
    ∀ i : Nets.Label, i.1 = b → ∀ x ∈ N.footprint r w i, ‖x-c‖ ≤ 40 * R →
      ∃ j ∈ ordinary e, label b e j = i := by
  rintro ⟨d,i⟩ (hb : d = b) x hx hxc
  subst d
  rw [← Grid.norm_embed, Grid.embed_sub] at hxc
  have ht := (N.mem_footprint.mp hx).2
  rw [norm_sub_rev] at ht
  obtain ⟨j,q,hj,hq⟩ := he i ((norm_sub_le_norm_sub_add_norm_sub _ (Grid.embed x) _).trans
    ((add_le_add ht hxc).trans (add_comm _ _).le))
  exact ⟨j, (mem_ordinary e j).mpr ⟨q,hj⟩,
    (label_inl b e hj).trans (congrArg (Prod.mk b) hq)⟩

theorem diameter (hn : 0 < n) (hℓ : N.length b = n*h) (p : Point 2)
    (x : Site) (hx : x ∈ Support.patch (mesh n) p (8*h))
    (y : Site) (hy : y ∈ Support.patch (mesh n) p (8*h)) :
    ‖x-y‖ ≤ 20 * N.length b := by
  have hi := Support.mem_patch.mp hx
  have hj := Support.mem_patch.mp hy
  rw [norm_sub_rev] at hj
  have hk := (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (add_le_add hi hj)
  change ‖(mesh n).val • Grid.embed x - (mesh n).val • Grid.embed y‖ ≤ _ at hk
  rw [← smul_sub, ← Grid.embed_sub, norm_smul, Grid.norm_embed,
    Real.norm_of_nonneg (mesh n).property.le] at hk
  apply le_of_mul_le_mul_left _ (mesh n).property
  rw [mul_left_comm, Root.length_physical hn hℓ]
  linarith [norm_nonneg ((mesh n).val • Grid.embed (x-y)), mul_nonneg (mesh n).property.le
    (norm_nonneg (x-y))]

theorem layout {e : I ↪ Index N L} {T : Grid.Table (Index N L)} {c : Site} {R : ℝ}
    (hn : 0 < n) (hℓ : N.length b = n*h) (hc : N.Comparable)
    (he : Complete N b w e c R) (hr : ∀ x : Site, ‖x-c‖ ≤ 40*R → x ∈ box r)
    (ht : ∀ j, Measurable (T.signal j)) (hs : Support.Inside T (mesh n) h)
    (W : Grid.Window) (ν : Grid.Law) :
    Mesh.Root.Block.Layout N W ν r w b (label b e) (ordinary e) (sheet N W ν r w b e T) c R := by
  refine ⟨hc, hr, distinct b e, he.full r, measurable_sheet W ν r w b e ht,
    fun x j hj => ?_, few e, ?_⟩
  · rw [sheet, ite_eq_left hj]
  intro i hi
  refine ⟨_, ?_, diameter hn hℓ (T.pos (e i))⟩
  intro x a
  simp only [sheet, ite_eq_right hi]
  exact hs.signal _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
