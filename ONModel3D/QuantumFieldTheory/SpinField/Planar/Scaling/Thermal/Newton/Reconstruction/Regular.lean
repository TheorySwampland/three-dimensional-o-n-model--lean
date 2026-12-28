module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! Stability and labelled removal along moving temperatures, including
positive changes of normalization of the limiting field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Collision FirstZero
open Collision.Removal (mark mark_map)

namespace Newton.Reconstruction

theorem law_regular {ν : State} {S : LatticeFamily} (hν : Return.Active ν)
    (hS : IsRawField S) (z : UnitFn) (a : Spacing) : RegularLaw (law ν S z a) where
  products := integrable_law ν hS z a
  stable := {
    symmetric := {
      perm := fun hp hn =>
        (moment_perm_left _ (hp.map Subtype.val) _).trans (moment_perm_right _ (hn.map Subtype.val) _)
      neutral := fun p n he => (law_moment_sign hν hS z a (windows p) (windows n)).2.2
        (by simpa only [List.length_map] using he)
      real := fun p n => (law_moment_sign hν hS z a (windows p) (windows n)).1 }
    halfPlane := (law_halfPlane hν hS z a).pull Subtype.val (fun f _ => f.property)
    edge := fun x y p n => Top.Edge.pull Subtype.val
      (law_edge hν hS z a x.property y.property (windows p) (windows n))
    nonneg := fun p n => (law_moment_sign hν hS z a (windows p) (windows n)).2.1
    vacuum := by simp [table, moment]
    remove := by
      intro x p n
      have he := law_moment_remove hν hS z a x.property (windows p) (windows n)
      change _ ≤ mark (fun y m => (moment (law ν S z a) [x.val] [y]).re *
        (moment (law ν S z a) (p.map Subtype.val) m).re) (n.map Subtype.val) at he
      rw [mark_map] at he
      exact he }

theorem row_regular (β : Band) (j : ℕ) (c : Spacing) :
    RegularLaw ((row β j).map (fun ω => c.val • ω)) := by
  let S : LatticeFamily := latticeField (fun _ => ⟨1, zero_lt_one⟩)
  have hs : IsRawField S := isLatticeField _
  let z := varianceUnit _ (Length.input β).positive.twoPoint_nonneg
  have he : law (XY.freeState β) S z (Decay.Flat.mesh j) = row β j := by
    unfold row
    rw [← (lattice_scaled hs (varianceUnit _ (input β).positive.twoPoint_nonneg)).eq_latticeField]
    rfl
  rw [← he]
  have h := law_regular (Return.Active.band β) hs (Collision.adjust c z) (Decay.Flat.mesh j)
  rw [FirstZero.Orbit.law_adjust _ hs] at h
  exact h

end Newton.Reconstruction

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.regularLaw_scaled (h : InWindow D P) {t : ℝ} (ht : 0 < t) :
    RegularLaw (P.map (fun ω => t • ω)) := by
  obtain ⟨b, u, _, _, hl⟩ := h
  exact RegularLaw.of_limit
    (fun j => Newton.Reconstruction.row_regular (b j) (u j) ⟨t, ht⟩)
    (fieldLimit_map_smul hl (tendsto_const_nhds (x := t)))

theorem InWindow.regularLaw (h : InWindow D P) : RegularLaw P := by
  have he : P.map (fun ω => (1 : ℝ) • ω) = P := by
    apply Subtype.ext
    change Measure.map (fun ω : Field 2 => (1 : ℝ) • ω) P.toMeasure = P.toMeasure
    simp only [one_smul]
    exact Measure.map_id
  exact he ▸ h.regularLaw_scaled one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
