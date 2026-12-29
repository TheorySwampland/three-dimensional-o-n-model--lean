module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed

/-! Multiply the missing posterior covariance by its denominator.
Only two adjusted full covariances and a fixed missing reading
remain. Solving this identity is triangular in the total degree. -/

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

variable [DecidableEq ι] {i : Site} {S : Finset Site}

theorem missing_connected (w : Density ι e) (hi : i ∈ S) (f g : regular hk) :
    convolve (adjust e i w S ⟨_,regular_one e⟩) (covariance (evaluation w (S.erase i)) f g) =
      marked w i S f g - convolve (read w (S.erase i) f) (marked w i S ⟨_,regular_one e⟩ g) := by
  let R := adjust e i w S ⟨_,regular_one e⟩
  let U := read w (S.erase i)
  have hu (v) : convolve R (U v) = adjust e i w S v := funext (missing_weight w hi v)
  have hv (v : Row ι hk) : convolve (U f) (convolve R v) = convolve (adjust e i w S f) v := by
    rw [← convolve_assoc e,convolve_comm (U f),hu]
  have ht : times ⟨_,regular_one e⟩ g = g := (times_comm ..).trans (times_unit e g)
  rw [marked_eq,marked_eq,ht]
  change convolve R (U (times f g) - convolve (U f) (U g)) =
    adjust e i w S (times f g) - convolve (adjust e i w S f) (read w S g) -
      convolve (U f) (adjust e i w S g - convolve R (read w S g))
  rw [convolve_sub,hu,← convolve_assoc e R,hu,convolve_sub,← hu g,hv,hv,
    sub_sub_sub_cancel_right]

theorem missing_recursion (w : Density ι e) (hi : i ∈ S) (f g : regular hk) (d : ι →₀ ℕ) :
    covariance (evaluation w (S.erase i)) f g d =
      times (disclosed e i S) (marked w i S f g d -
        convolve (read w (S.erase i) f) (marked w i S ⟨_,regular_one e⟩ g) d -
        ∑ a ∈ earlier d, times (adjust e i w S ⟨_,regular_one e⟩ a.1)
          (covariance (evaluation w (S.erase i)) f g a.2)) := by
  have ht := congrFun (missing_connected w hi f g) d
  rw [Pi.sub_apply,convolve,← add_sum_erase _ _ (show (0,d) ∈ antidiagonal d from
    mem_antidiagonal.mpr (zero_add d))] at ht
  rw [← ht,earlier,add_sub_cancel_right,← times_assoc,disclosed_adjust w hi,
    times_comm,times_unit e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
