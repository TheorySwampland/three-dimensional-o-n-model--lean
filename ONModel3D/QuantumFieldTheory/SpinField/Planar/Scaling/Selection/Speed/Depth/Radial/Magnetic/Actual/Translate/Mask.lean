module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Crop
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! Move the annuli with the test while keeping the original
finite volume and its cutoff energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

open Meet.Reading.Orbit.Insertion (Degree)

def deleted (u : Site) (P : Precision) (H : Layers A) (r : ℕ) (R : Finset (Fin (d+1)))
    (V : Finset Site) (x : Word (Word A m × U) N) :=
  ∑ v ∈ V, if keep m r R (v-width m • u) then cellValue P H r (Fibre.fine x) v else 0

def sheet (u : Site) (P : Precision) (H : Layers A) (r : ℕ) (R : Finset (Fin (d+1)))
    (x : Word (Word A m × U) N) := deleted u P H r R (full m N) x

theorem sheet_degree (u : Site) (P : Precision) (H : Layers A) (r m N d : ℕ) (U : Type) :
    Degree 1 (fun R : Finset (Fin (d+1)) =>
      (sheet u P H r R : Word (Word A m × U) N → ℝ)) := by
  let g (v : Site) (R : Finset (Fin (d+1))) (x : Word (Word A m × U) N) :=
    if keep m r R (v-width m • u) then cellValue P H r (Fibre.fine x) v else 0
  have hg (v : Site) (_ : v ∈ full m N) : Degree 1 (g v) := by
    by_cases hv : ∃ i : Fin (d+1), mark m r i.val (v-width m • u)
    · obtain ⟨i,hi⟩ := hv
      have hs (R : Finset (Fin (d+1))) : keep m r R (v-width m • u) ↔ i ∉ R := by
        refine ⟨fun h e => h i e hi,fun h j hj hm => h ?_⟩
        rwa [Fin.ext (Update.Ring.disjoint hi hm)]
      refine Degree.basic {i} (by simp) ?_
      intro R S h
      funext x
      simp only [g,hs,h i (mem_singleton_self _)]
    refine Degree.basic ∅ (by simp) ?_
    intro R S _
    have he (T : Finset (Fin (d+1))) : keep m r T (v-width m • u) := fun i _ hi => hv ⟨i,hi⟩
    funext x
    simp only [g,ite_eq_left (he R),ite_eq_left (he S)]
  have he : (fun R => ∑ v ∈ full m N, g v R) =
      fun R => (sheet u P H r R : Word (Word A m × U) N → ℝ) := by
    funext R x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact Degree.sum _ g hg


theorem sheet_empty (u : Site) (P : Precision) (H : Layers A) (r d : ℕ) :
    (sheet u P H r (∅ : Finset (Fin (d+1))) : Word (Word A m × U) N → ℝ) =
      panel P H r (∅ : Finset (Fin (d+1))) := by
  funext x
  simp [sheet,deleted,panel,masked,Update.Ring.keep]

theorem deleted_bound (hN : Within P (combine N m)) (hr : r ≤ combine N m)
    (H : Layers A) (R : Finset (Fin (d+1))) {V : Finset Site} (hV : V ⊆ full m N)
    (x : Word (Word A m × U) N) :
    |deleted u P H r R V x| ≤ P.H^4 := by
  have hc : (V.card:ℝ) ≤ P.H :=
    (Nat.cast_le.mpr (card_le_card hV)).trans (hN.lower (by omega : 3*combine N m/4 ≤ combine N m)).volume
  refine P.sum_bound (n := 3) V hc fun v _ => ?_
  unfold cellValue
  split
  · split
    · exact partial_bound P (hN.lower hr).length H _
    rw [abs_zero]
    exact (P.pow_pos _).le
  rw [abs_zero]
  exact (P.pow_pos _).le


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
