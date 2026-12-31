module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A one-letter replacement bound survives the limit of the finite
records. Transpositions permit arbitrary exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor

open Finset MeasureTheory Filter Reference
open Meet.Reading (event measurable_event project)
open Recovery.Letter (Word)
open scoped Classical ENNReal symmDiff

variable {A : Type} {i : Site} {a b : A} {c : ℝ} {R : ℕ}

def flip (i : Site) (a b : A) (x : Site → A) (j : Site) : A :=
  if j = i then Equiv.swap a b (x j) else x j

def swap (i : Site) (a b : A) (x : Word A R) : Word A R :=
  fun j => if j.val = i then Equiv.swap a b (x j) else x j

def Robust (q : Word A R → ℝ) (c : ℝ) : Prop :=
  ∀ i a b x, c*q (swap i a b x) ≤ q x

theorem preimage (i : Site) (a b : A) (x : Word A R) :
    flip i a b ⁻¹' event (box R) x = event (box R) (swap i a b x) := by
  ext y
  change (box R).restrict (flip i a b y) = x ↔ (box R).restrict y = swap i a b x
  constructor
  · intro h
    funext j
    rw [← h]
    change y j.val = if j.val = i then Equiv.swap a b (flip i a b y j.val) else flip i a b y j.val
    by_cases hj : j.val = i <;> simp [flip,hj]
  · intro h
    funext j
    have he : y j.val = if j.val = i then Equiv.swap a b (x j) else x j := congrFun h j
    change flip i a b y j.val = x j
    unfold flip
    rw [he]
    by_cases hj : j.val = i <;> simp [hj]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}

theorem flip_measurable (i : Site) (a b : A) : Measurable (flip i a b) := by
  refine Measurable.of_eval fun j => ?_
  by_cases he : j = i
  · simpa only [Function.comp_def,flip,ite_eq_left he] using ((measurable_of_finite (Equiv.swap a b)).comp
      (measurable_pi_apply (X := fun _ : Site => A) j))
  simpa only [flip,ite_eq_right he] using (measurable_pi_apply (X := fun _ : Site => A) j)

def Protected (p : Letters A) (c : ℝ) : Prop :=
  ∀ᶠ R : ℕ in atTop, Robust (entries p (box R)) c

omit [Fintype A] [MeasurableSingletonClass A] in
theorem transferred {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → Seed.Table A}
    (hq : Arrives l q p)
    (h : ∀ᶠ R : ℕ in atTop, ∀ᶠ j in l, Robust (q j 0 R) c) : Protected p c := by
  filter_upwards [h] with R hr i a b x
  exact le_of_tendsto_of_tendsto ((hq 0 R (swap i a b x)).const_mul c) (hq 0 R x)
    (hr.mono fun j hj => hj i a b x)

theorem Protected.test (h : Protected p c) (hc : 0 ≤ c) (i : Site) (a b : A)
    {S : Set (Site → A)} (hs : MeasurableSet S) :
    c * p.toMeasure.real (flip i a b ⁻¹' S) ≤ p.toMeasure.real S := by
  rw [← map_measureReal_apply (flip_measurable i a b) hs]
  refine measure_le hc ?_ hs
  filter_upwards [h] with R hr x
  rw [map_measureReal_apply (flip_measurable i a b) (measurable_event _ _),preimage]
  exact hr i a b x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor
end
