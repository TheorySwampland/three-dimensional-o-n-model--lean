module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift

/-! Differentiate the underlying numerator identity, before
cancelling the full observation denominator. The path need only be
polynomial at each fixed multi-index. -/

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

open Letter.Center
open Restart.Layer (potentialMap shiftMap)

variable {ι : Type*} [DecidableEq ι]

variable {w : ℝ → Density ι e}

omit [DecidableEq ι] in
theorem numerator_velocity (hw : ∀ d, Radial d.degree (fun s => (w s).entry d))
    (S : Finset Site) (f : regular hk) (t : ℝ) (d : ι →₀ ℕ) :
    velocity (fun s => numerator (w s) S f d) t =
      finite_step e S (times (velocity (fun s => (w s).entry d) t) f) := by
  let L := (finite_step e S).comp (multiply f)
  have h : (fun s => numerator (w s) S f d) = fun s => L ((w s).entry d) :=
    funext fun _ => congrArg (finite_step e S) (times_comm _ _)
  rw [h,(hw d).velocity_map L,times_comm]
  rfl

theorem differentiated (hw : ∀ d, Radial d.degree (fun s => (w s).entry d))
    (S : Finset Site) (f : regular hk) (t : ℝ) :
    convolve (fun a => finite_step e S (velocity (fun s => (w s).entry a) t)) (read (w t) S f) +
      convolve (surface (w t) S) (fun a => velocity (fun s => read (w s) S f a) t) =
      fun a => finite_step e S (times (velocity (fun s => (w s).entry a) t) f) := by
  funext d
  have hn : (fun s => convolve (surface (w s) S) (read (w s) S f) d) =
      fun s => numerator (w s) S f d := funext fun _ => congrFun (equation ..) _
  have hq := convolve_velocity (u := fun s => surface (w s) S)
    (v := fun s => read (w s) S f) (fun a => (hw a).map (finite_step e S))
    (radial_read hw S f) t d
  have hs (a) : velocity (fun s => surface (w s) S a) t =
      finite_step e S (velocity (fun s => (w s).entry a) t) :=
    (hw a).velocity_map (finite_step e S) t
  rw [hn,numerator_velocity hw] at hq
  simp_rw [hs] at hq
  exact hq.symm

theorem solve (u : Density ι e) (S : Finset Site) (f : regular hk)
    (A B D : Row ι hk)
    (h : convolve (convolve (surface u S) A) (read u S f) +
      convolve (surface u S) D = convolve (surface u S) B) :
    D = B - convolve A (read u S f) := by
  apply surface_injective u S
  rw [convolve_sub,← convolve_assoc e]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
