module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Convolution

/-! Rapid coefficient errors may be propagated through the normalized
denominator. In particular any common formal factor, including the
whole contribution of a far region, cancels out at all finite orders. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

variable {w z : ℕ → Density ι e} {S T : ℕ → Finset Site}
    {f : ℕ → regular hk} {v : Potential ι hk}

theorem restore
    (hw : ∀ d, Moderate (fun n => (w n).entry d))
    (hf : Moderate f)
    (h : ∀ d, Close (fun n => numerator (w n) (S n) (f n) d)
      (fun n => convolve (surface (w n) (S n)) (v n) d))
    (d : ι →₀ ℕ) :
    Close (response w S f d) (fun n => v n d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    let a (x : (ι →₀ ℕ) × (ι →₀ ℕ)) :=
      observe e S (fun n => (w n).entry x.1)
    have hs := Close.sum (earlier d)
      (fun x => productSeq (a x) (response w S f x.2))
      (fun x => productSeq (a x) (fun n => v n x.2))
      (fun x hx => (Close.refl _).product (ih x.2 (earlier_mem hx).2)
        ((hw _).observe e S) (moderate_response S hw hf x.2))
    have ht := (h d).sub hs
    change Close
      (fun n => finite_step e (S n) (times ((w n).entry d) (f n)) -
        ∑ x ∈ earlier d, times (finite_step e (S n) ((w n).entry x.1))
          (read (w n) (S n) (f n) x.2))
      (fun n => (∑ x ∈ antidiagonal d, times (finite_step e (S n) ((w n).entry x.1))
          (v n x.2)) -
        ∑ x ∈ earlier d, times (finite_step e (S n) ((w n).entry x.1)) (v n x.2)) at ht
    simp_rw [← recursion,isolate,add_sub_cancel_right] at ht
    exact ht

theorem cancel
    (hw : ∀ d, Moderate (fun n => (w n).entry d))
    (hz : ∀ d, Moderate (fun n => (z n).entry d)) (hf : Moderate f)
    (hs : ∀ d, Close (fun n => surface (w n) (S n) d)
      (fun n => convolve (v n) (surface (z n) (T n)) d))
    (hn : ∀ d, Close (fun n => numerator (w n) (S n) (f n) d)
      (fun n => convolve (v n) (numerator (z n) (T n) (f n)) d))
    (d : ι →₀ ℕ) :
    Close (response w S f d) (response z T f d) := by
  refine restore (v := fun n => read (z n) (T n) (f n)) hw hf (fun a => ?_) d
  have hh := Close.sum (antidiagonal a)
    (fun x => productSeq (fun n => surface (w n) (S n) x.1) (response z T f x.2))
    (fun x => productSeq (fun n => convolve (v n) (surface (z n) (T n)) x.1)
      (response z T f x.2))
    (fun x _ => (hs _).product (Close.refl _) ((hw _).observe e S)
      (moderate_response T hz hf x.2))
  have he : Close (fun n => convolve (surface (w n) (S n)) (read (z n) (T n) (f n)) a)
      (fun n => convolve (convolve (v n) (surface (z n) (T n)))
        (read (z n) (T n) (f n)) a) := hh
  simp_rw [shifted_equation] at he
  exact (hn a).trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
