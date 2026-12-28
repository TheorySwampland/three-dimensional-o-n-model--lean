module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Comparison

/-! Two actual projected walls and the two local four-cluster events
of Fl12. Deletion is uniform before choosing either geometric parameter,
the lattice length, the charge preparation or the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram
open Thermal.Ring (radius)
open Bond (Sample)
open Wall (Frame Geometry)
open scoped ENNReal

variable {B K n : ℕ} {a : Frame Sample} {b d m : ℝ} {v : Belt Sample B K}

/-- The kernel used to test critical charged losses is the same
experiment used in the comparison with the heated belt. -/
theorem experiment (hs : v.spin = Prod.fst)
    (hv : v.law n betaChi = law K (radius B K n) betaChi)
    (hg : Geometry a.pair B K n)
    (he : ∀ e, Bond.Local (Wall.active B K n e) (a.event v n m e)) :
    a.Experiment v n m (Bond.kernel (fun _ => betaChi)) := by
  refine ⟨inferInstance, ?_, ?_, fun e => (he e).measurable, ?_⟩
  · rw [hv, critical_law]
    rfl
  · rw [hs]
    exact Bond.keeps _
  · intro e
    exact ((he e).compl.mono (hg.region e)).depends _

theorem local_ends (hg : Geometry a.pair B K n)
    (he : ∀ e, Bond.Local (Wall.active B K n e) (a.event v n m e)) (e : Bool) :
    Bond.Local (ends K (radius B K n)) (a.event v n m e) :=
  (he e).mono ((Wall.active_subset B K n e).trans (subset hg.collar hg.size hg.fits))

/-- The record argument for `Cut.of_record` with the marked annular laws. -/
def Dominates.frame {D : ℝ} (h : Dominates K (radius B K n) b D)
    (hs : v.spin = Prod.fst) (hv : ∀ β, v.law n β = law K (radius B K n) β)
    (hg : Geometry a.pair B K n)
    (he : ∀ e, Bond.Local (Wall.active B K n e) (a.event v n m e)) (d : ℝ) :
    let q := a.trial v n m d
    Record ℝ≥0∞ (v.law n betaChi).toMeasure (v.law n b).toMeasure q.good
      (fun ω => ENNReal.ofReal (q.wall false (v.spin ω) * q.wall true (v.spin ω))) D := by
  dsimp only
  rw [hv, hv, hs]
  have hk := hg.size
  exact h.wallRecord (by omega) hg.fits.radius_pos _ a.pair.measurable hg.depends (local_ends hg he)

/-- The deletion line of `Exclusion.Cut` on the real two-colour graph.
The same conclusion holds for any local event in place of each
endpoint test. No bound on either wall's size enters the constant. -/
theorem deletion (ht : Current.BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ {B K n : ℕ} (v : Belt Sample B K),
      v.spin = Prod.fst → (∀ β, v.law n β = law K (radius B K n) β) →
      ∀ (a : Frame Sample) (m d : ℝ), Geometry a.pair B K n →
      (∀ e, Bond.Local (Wall.active B K n e) (a.event v n m e)) →
      ∀ b ∈ Set.Icc 0 betaChi,
      let q := a.trial v n m d
      IsFiniteMeasure (q.tilt v.spin (v.law n b)) ∧
      (q.critical v n).real q.good ≤ D * (q.tilt v.spin (v.law n b)).real q.good := by
  obtain ⟨D, hD, h⟩ := uniform ht
  refine ⟨D, hD, fun {B K n} v hs hv a m d hg he b hb => ?_⟩
  have hd := h B K n v.collar v.size hg.fits b hb
  have hf : IsFiniteMeasure ((a.trial v n m d).tilt v.spin (v.law n b)) :=
    a.pair.finite v.measurable _
  exact ⟨hf, (a.trial v n m d).deletion_of_record v.spin _ _ hD.le hf
    (hd.frame hs hv hg he d)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
