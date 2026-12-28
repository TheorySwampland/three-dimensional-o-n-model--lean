module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Lattice

/-! The Wick inputs for the two resampling regions can use the
same pointwise bounds. Reopening sites are far from both walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale StatisticalMechanics
open Trial.Magnetic (Tag)
open Trial.Magnetic.Joint (Copies Lattice)
open Trial.Substitute (remain)

variable {ν : State} {R : ℕ} {N X E F γ : ℝ} {t : Grid ν R N}
    {W T : Finset Site} {Y₀ Y : Panel} {A : Finset Tag}
    (q : t.Visit W) (c : Copies X (inside q (remain Y₀ Y q.cut)) 1)

private theorem lattice (a : Bridge.Calibration ν E F γ)
    (hs : ∀ j ∈ A, ∀ x ∈ j.2.1, move x
      (box (if j = q.trial then t.length q.i / 16 else t.reopen q.i)) ⊆ T) :
    Lattice ν T A (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) where
  inside j hj x hx := hs _ hj _ hx (Prediction.gap_le.mp
    ((Prediction.gap_self x).le.trans (Nat.zero_le _)))
  single j hj := by
    have hh := mean_bound a (hs _ hj)
    by_cases he : j = q.trial
    · simpa only [selected,ite_eq_left he] using hh
    · simpa only [selected,ite_eq_right he] using hh
  pair _ _ _ _ := le_rfl

private theorem clearance {j : Tag} (hj : j ∈ insert q.trial q.interior ∪ c.labels)
    {x : Site} (hx : x ∈ j.2.1) :
    move x (box (if j = q.trial then t.length q.i / 16 else t.reopen q.i)) ⊆ q.T \ q.Q := by
  by_cases he : j = q.trial
  · rw [ite_eq_left he]
    exact q.trial_open (he ▸ hx)
  rw [ite_eq_right he]
  rcases mem_union.mp hj with hj|hj
  · exact q.old_open ((mem_insert.mp hj).resolve_left he) hx
  exact white_room q c hj hx

theorem pinned (a : Bridge.Calibration ν E F γ) :
    Lattice ν (q.T \ q.Q) (q.interior ∪ c.labels)
      (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) := by
  refine lattice q a fun j hj x hx => clearance q c ?_ hx
  exact union_subset_union (subset_insert _ _) (Subset.refl _) hj

theorem parent (a : Bridge.Calibration ν E F γ) :
    Lattice ν q.T (insert q.trial q.interior ∪ c.labels)
      (selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial) (B ν) :=
  lattice q a fun _ hj _ hx => (clearance q c hj hx).trans sdiff_subset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
