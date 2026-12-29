module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition

/-! Read the variation of a normalized posterior by comparing
its two numerator equations. The only discarded product has at
least two copies of the added multi-index. -/

public section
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

variable [DecidableEq ι] {a d : ι →₀ ℕ}

omit [DecidableEq ι] in
theorem jump_sub (a : ι →₀ ℕ) (x y : Row ι hk) :
    jump a (x-y) = jump a x - jump a y := by
  funext b
  simp only [jump,Pi.sub_apply]
  split <;> simp

theorem change_row (w : Density ι e) (ha : a ≠ 0) (v : regular hk) (S : Finset Site)
    (f : regular hk) :
    read (tilt w ha v) S f - read w S f = jump a (read w S (times f v) -
      convolve (read w S v) (read (tilt w ha v) S f)) := by
  have h := equation (tilt w ha v) S f
  rw [tilt_surface,convolve_add,jump_convolve,tilt_numerator] at h
  apply surface_injective w S
  rw [convolve_sub,equation,convolve_comm _ (jump a _),jump_convolve,
    convolve_comm _ (surface w S),convolve_sub,equation,← convolve_assoc e,equation,jump_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

theorem tilt_low (w : Density ι e) (ha : a ≠ 0) (v : regular hk) (S : Finset Site)
    (f : regular hk) (hd : d.degree < a.degree) :
    read (tilt w ha v) S f d = read w S f d := by
  have hc := congrFun (change_row w ha v S f) d
  rw [Pi.sub_apply,jump_low _ hd] at hc
  exact sub_eq_zero.mp hc

theorem tilt_change (w : Density ι e) (ha : a ≠ 0) (v : regular hk) (S : Finset Site)
    (f : regular hk) (hd : d.degree < a.degree) :
    read (tilt w ha v) S f (d+a) - read w S f (d+a) = covariance (evaluation w S) f v d := by
  have hc := congrFun (change_row w ha v S f) (d+a)
  rw [Pi.sub_apply,jump_add,Pi.sub_apply,convolve_comm] at hc
  rw [hc]
  change _ = read w S (times f v) d - convolve (read w S f) (read w S v) d
  apply congrArg (read w S (times f v) d - ·)
  unfold convolve
  refine sum_congr rfl fun x hx => ?_
  have hx' := Finsupp.degree_mono (le_self_add.trans_eq (mem_antidiagonal.mp hx))
  rw [tilt_low w ha v S f (lt_of_le_of_lt hx' hd)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
