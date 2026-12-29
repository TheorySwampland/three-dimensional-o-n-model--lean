module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Unweight

/-! The adjusted covariance at a missing output is a finite sum
of covariances in the full output, multiplied by fixed letter masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι] {i : Site} {S : Finset Site}

def marker (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) : regular hk :=
  flag {i} x ⟨_,regular_one e⟩

omit [DecidableEq ι] in
theorem marker_times (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    (f : regular hk) :
    times (marker e i x) f = flag {i} x f := by
  rw [marker,times_comm,multiply_cut,times_unit e]

def marked (w : Density ι e) (i : Site) (S : Finset Site) (f g : regular hk) (d : ι →₀ ℕ) :=
  ∑ x : ↥({i} : Finset Site) → A, times (marker e i x)
    (covariance (evaluation w S) (times (undoLetter e i x) f) g d)

omit [DecidableEq ι] in
theorem left_sum {I : Type*} (U : Finset I) (f : I → regular hk) (z : regular hk) :
    times (∑ a ∈ U, f a) z = ∑ a ∈ U, times (f a) z := by
  rw [times_comm]
  exact (map_sum (multiply z) _ _).trans (sum_congr rfl fun _ _ => times_comm ..)

theorem marked_eq (w : Density ι e) (i : Site) (S : Finset Site) (f g : regular hk) :
    marked w i S f g = adjust e i w S (times f g) -
      convolve (adjust e i w S f) (read w S g) := by
  funext d
  have hm (x : ↥({i} : Finset Site) → A) (u : regular hk) :
      times (marker e i x) u = multiply (marker e i x) u := rfl
  have hb (x : ↥({i} : Finset Site) → A) (u : regular hk) :
      flag {i} x u = multiply (marker e i x) u := (marker_times e i x u).symm
  simp only [marked,covariance,convolve,hm,map_sub,map_sum,sum_sub_distrib,Pi.sub_apply,
    adjust,hb,left_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by rw [times_assoc]; rfl
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (times_assoc ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
