module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree
import Mathlib.Tactic.Positivity

/-! Mask the finitely many retained summands of the energy by deleted
rings. Each summand sees at most one deletion flag, and each masked
sum has the same uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset
open Meet.Reading.Orbit.Insertion (Degree)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {A U : Type} {m N r d n : ℕ} {P : Precision}

def keep (m r : ℕ) (R : Finset (Fin (d+1))) (v : Site) := ∀ i ∈ R, ¬ mark m r i.val v

def masked (P : Precision) (H : Layers A) (r : ℕ) (R : Finset (Fin (d+1)))
    (V : Finset Site) (x : Word (Word A m × U) N) :=
  ∑ v ∈ V, if keep m r R v then cellValue P H r (Fibre.fine x) v else 0

def full (m N : ℕ) := box (3*combine N m/4)

def panel (P : Precision) (H : Layers A) (r : ℕ) (R : Finset (Fin (d+1)))
    (x : Word (Word A m × U) N) := masked P H r R (full m N) x

theorem degree (P : Precision) (H : Layers A) (r m N d : ℕ) (U : Type) :
    Degree 1 (fun R : Finset (Fin (d+1)) =>
      (panel P H r R : Word (Word A m × U) N → ℝ)) := by
  let g (v : Site) (R : Finset (Fin (d+1))) (x : Word (Word A m × U) N) :=
    if keep m r R v then cellValue P H r (Fibre.fine x) v else 0
  have hg (v : Site) (_ : v ∈ full m N) : Degree 1 (g v) := by
    by_cases hv : ∃ i : Fin (d+1), mark m r i.val v
    · obtain ⟨i,hi⟩ := hv
      have hs (R : Finset (Fin (d+1))) : keep m r R v ↔ i ∉ R := by
        refine ⟨fun h e => h i e hi,fun h j hj hm => h ?_⟩
        rwa [Fin.ext (Ring.disjoint hi hm)]
      refine Degree.basic {i} (by simp) ?_
      intro R S h
      funext x
      simp only [g,hs,h i (mem_singleton_self _)]
    refine Degree.basic ∅ (by simp) ?_
    intro R S _
    have he (T : Finset (Fin (d+1))) : keep m r T v := fun i _ hi => hv ⟨i,hi⟩
    funext x
    simp only [g,ite_eq_left (he R),ite_eq_left (he S)]
  have he : (fun R => ∑ v ∈ full m N, g v R) =
      fun R => (panel P H r R : Word (Word A m × U) N → ℝ) := by
    funext R x
    rw [Finset.sum_apply]
    rfl
  rw [← he]
  exact Degree.sum _ g hg

theorem empty (P : Precision) (H : Layers A) (d : ℕ)
    (hr : r ≤ combine N m/16) (x : Word (Word A m × U) N) :
    panel P H r (∅ : Finset (Fin (d+1))) x =
      energy (stub P H r) (combine N m) (Fibre.fine x) := by
  simp [panel,masked,full,keep,energy_cells P H hr]

theorem bounded (hN : Within P (combine N m)) (hr : r ≤ combine N m)
    (H : Layers A) (R : Finset (Fin (d+1))) {V : Finset Site} (hV : V ⊆ full m N)
    (x : Word (Word A m × U) N) :
    |masked P H r R V x| ≤ P.H^4 := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
