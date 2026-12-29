module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition

/-! The common exterior factor cancels even with a second test
inserted outside the shell. This gives small connected readings for
every coefficient of the finite normalized posterior. -/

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

variable [DecidableEq ι] {S : ℕ → Finset Site}
    {i : Fin (k+1)} {w y z : ℕ → Density ι e} {f g : ℕ → regular hk}

theorem joint (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hf : Moderate f) (hf' : Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : Away i g) (d : ι →₀ ℕ) :
    Close (response w S (productSeq f g) d)
      (fun n => convolve (read (w n) (S n) (g n)) (read (z n) (middleBox i n) (f n)) d) := by
  have hw := h.bound hy hz
  refine restore (v := fun n => convolve (read (w n) (S n) (g n))
    (read (z n) (middleBox i n) (f n))) hw (hf.product hg) (fun a => ?_) d
  have ha := Close.sum (antidiagonal a)
    (fun x => productSeq (fun n => numerator (w n) (S n) (g n) x.1)
      (response z (middleBox i) f x.2))
    (fun x => productSeq (fun n => convolve (numerator (y n) (S n) (g n))
      (surface (z n) (middleBox i n)) x.1) (response z (middleBox i) f x.2))
    (fun x _ => (distant he hv h hy hz hi ho hg hg' x.1).product (Close.refl _)
      (((hw _).product hg).observe e S) (moderate_response _ hz hf x.2))
  have hb : Close (fun n => convolve (numerator (w n) (S n) (g n))
        (read (z n) (middleBox i n) (f n)) a)
      (fun n => convolve (convolve (numerator (y n) (S n) (g n))
        (surface (z n) (middleBox i n))) (read (z n) (middleBox i n) (f n)) a) := ha
  simp_rw [shifted_equation] at hb
  simp_rw [← convolve_assoc e,equation]
  exact (paired he hv h hy hz hi ho hf hf' hg hg' a).trans hb.symm

theorem disconnected (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hf : Moderate f) (hf' : Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : Away i g) (d : ι →₀ ℕ) :
    Small (bracket w S f g d) := by
  have hw := h.bound hy hz
  have hc := Close.sum (antidiagonal d)
    (fun x => productSeq (response w S g x.1) (response w S f x.2))
    (fun x => productSeq (response w S g x.1) (response z (middleBox i) f x.2))
    (fun x _ => (Close.refl _).product (he.divide hv h hy hz hi ho hf hf' x.2)
      (moderate_response S hw hg x.1) (moderate_response S hw hf x.2))
  have ha : Close (fun n => convolve (read (w n) (S n) (g n)) (read (w n) (S n) (f n)) d)
      (fun n => convolve (read (w n) (S n) (g n)) (read (z n) (middleBox i n) (f n)) d) := hc
  have hb := (joint he hv h hy hz hi ho hf hf' hg hg' d).trans ha.symm
  simp_rw [convolve_comm (read _ _ (g _))] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
