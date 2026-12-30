module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Probability

/-! The Wick inputs for the two resampling regions can use the same
pointwise bounds, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

variable {β : ℝ}

open Finset Scale StatisticalMechanics
open Trial.Magnetic (Tag)
open Trial.Substitute (remain)

variable {ν : State} {R : ℕ} {N X E F γ : ℝ} {t : Grid β ν R N}
    {W T : Finset Site} {Y₀ Y : Panel} {A : Finset Trial.Magnetic.Tag}
    (q : t.Visit W) (c : Trial.Magnetic.Joint.Copies X (inside q (Trial.Substitute.remain Y₀ Y q.cut)) 1)

variable [Coupling β] in
private theorem lattice (a : Bridge.Calibration β ν E F γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hs : ∀ j ∈ A, ∀ x ∈ j.2.1, move x
      (box (if j = q.trial then t.length q.i / 16 else t.reopen q.i)) ⊆ T) :
    Trial.Magnetic.Joint.Lattice β ν T A (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) where
  inside j hj x hx := hs _ hj _ hx (Prediction.gap_le.mp
    ((Prediction.gap_self x).le.trans (Nat.zero_le _)))
  single j hj := by
    have hT : (if j = q.trial then t.length q.i / 16 else t.reopen q.i) ≤ R := by
      refine le_trans ?_ (outer_radius t.resolution.inner t.ratio).le
      split
      · exact (Nat.div_le_self _ _).trans (length_le t q.active)
      exact reopen_le t q.active
    have hh := mean_bound a (Length.window_mono (Length.in_band a.free.band) hT hmass) (hs _ hj)
    by_cases he : j = q.trial
    · simpa only [selected,ite_eq_left he] using hh
    · simpa only [selected,ite_eq_right he] using hh
  pair _ _ _ _ := le_rfl

private theorem clearance {j : Trial.Magnetic.Tag} (hj : j ∈ insert q.trial q.interior ∪ c.labels)
    {x : Site} (hx : x ∈ j.2.1) :
    move x (box (if j = q.trial then t.length q.i / 16 else t.reopen q.i)) ⊆ q.T \ q.Q := by
  by_cases he : j = q.trial
  · rw [ite_eq_left he]
    exact q.trial_open (he ▸ hx)
  rw [ite_eq_right he]
  rcases mem_union.mp hj with hj|hj
  · exact q.old_open ((mem_insert.mp hj).resolve_left he) hx
  exact white_room q c hj hx

variable [Coupling β] in
theorem pinned (a : Bridge.Calibration β ν E F γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1) :
    Trial.Magnetic.Joint.Lattice β ν (q.T \ q.Q) (q.interior ∪ c.labels)
      (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) := by
  refine lattice q a hmass fun j hj x hx => clearance q c ?_ hx
  exact union_subset_union (subset_insert _ _) (Subset.refl _) hj

variable [Coupling β] in
theorem parent (a : Bridge.Calibration β ν E F γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1) :
    Trial.Magnetic.Joint.Lattice β ν q.T (insert q.trial q.interior ∪ c.labels)
      (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) :=
  lattice q a hmass fun _ hj _ hx => (clearance q c hj hx).trans sdiff_subset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
