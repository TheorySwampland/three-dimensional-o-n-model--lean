module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift.Definition

/-! A single marked direction multiplies the finite Gibbs density by
one plus a test times a monomial. The true posterior denominator is
invertible, so its convolution can be cancelled without any summability
hypothesis on the formal variables. -/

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

open MvPowerSeries

variable [DecidableEq ι] {a : ι →₀ ℕ}

def tilt (w : Density ι e) (ha : a ≠ 0) (v : regular hk) : Density ι e where
  entry := w.entry + jump a (fun b => times (w.entry b) v)
  initial := by
    have hz : ¬ a ≤ 0 := fun h => ha (nonpos_iff_eq_zero.mp h)
    rw [Pi.add_apply,jump,ite_eq_right hz,add_zero,w.initial]

omit [DecidableEq ι] in
theorem tilt_surface (w : Density ι e) (ha : a ≠ 0) (v : regular hk) (S : Finset Site) :
    surface (tilt w ha v) S = surface w S + jump a (numerator w S v) := by
  funext b
  change finite_step e S (w.entry b + jump a (fun c => times (w.entry c) v) b) =
    finite_step e S (w.entry b) + jump a (numerator w S v) b
  rw [map_add]
  unfold jump
  split
  · rfl
  rw [map_zero]

omit [DecidableEq ι] in
theorem tilt_numerator (w : Density ι e) (ha : a ≠ 0) (v : regular hk) (S : Finset Site)
    (f : regular hk) :
    numerator (tilt w ha v) S f = numerator w S f + jump a (numerator w S (times f v)) := by
  funext b
  change finite_step e S (times (w.entry b + jump a (fun c => times (w.entry c) v) b) f) =
    finite_step e S (times (w.entry b) f) + jump a (numerator w S (times f v)) b
  rw [left_add,map_add]
  unfold jump
  split
  · rw [times_assoc,times_comm v f]
    rfl
  rw [times_comm (0 : regular hk),show times f 0 = 0 from map_zero (multiply f),map_zero]

theorem surface_injective (w : Density ι e) (S : Finset Site) :
    Function.Injective (convolve (surface w S)) := by
  intro u v huv
  funext d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have ht (z : Row ι hk) : convolve (surface w S) z d =
        z d + ∑ x ∈ earlier d, times (finite_step e S (w.entry x.1)) (z x.2) :=
      isolate w S z d
    have he := congrFun huv d
    rw [ht,ht] at he
    have hs : (∑ x ∈ earlier d, times (finite_step e S (w.entry x.1)) (u x.2)) =
        ∑ x ∈ earlier d, times (finite_step e S (w.entry x.1)) (v x.2) :=
      sum_congr rfl fun _ hx => congrArg _ (ih _ (earlier_mem hx).2)
    rw [hs] at he
    exact add_right_cancel he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
