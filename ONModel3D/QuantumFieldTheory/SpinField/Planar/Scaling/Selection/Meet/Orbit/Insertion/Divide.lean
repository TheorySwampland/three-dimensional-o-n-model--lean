module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cancellation

/-! The observations of the two sides of a vacant shell are
approximately independent. Both parts of the normalized reading
carry the same remote density, which cancels coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset Site}
    {i : Fin (k+1)} {w y z : ℕ → Density ι e} {f g : ℕ → regular hk}

def RowBound (w : ℕ → Density ι e) : Prop :=
  ∀ d, Moderate (fun n => (w n).entry d)

def RowSupport (w : ℕ → Density ι e) (V : ℕ → Finset Site) : Prop :=
  ∀ d, Inside V (fun n => (w n).entry d)

def RowAway (w : ℕ → Density ι e) (i : Fin (k+1)) : Prop :=
  ∀ d, Away i (fun n => (w n).entry d)

def Factors (w y z : ℕ → Density ι e) : Prop :=
  ∀ n, (w n).entry = convolve (y n).entry (z n).entry

theorem Factors.bound (h : Factors w y z) (hy : RowBound y) (hz : RowBound z) :
    RowBound w := by
  intro d
  unfold Factors at h
  simp_rw [h,convolve]
  exact Moderate.sum (antidiagonal d)
    (fun a => productSeq (fun n => (y n).entry a.1) (fun n => (z n).entry a.2))
    fun _ _ => (hy _).product (hz _)

theorem Screen.denominator (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (d : ι →₀ ℕ) :
    Close (fun n => surface (w n) (S n) d)
      (fun n => convolve (surface (y n) (S n)) (surface (z n) (middleBox i n)) d) := by
  change Close (fun n => finite_step e (S n) ((w n).entry d)) _
  unfold Factors at h
  simp_rw [h,convolve,map_sum]
  refine Close.sum (antidiagonal d)
    (fun x n => finite_step e (S n) (times ((y n).entry x.1) ((z n).entry x.2)))
    (fun x n => times (surface (y n) (S n) x.1) (surface (z n) (middleBox i n) x.2))
    (fun x _ => ?_)
  simp_rw [times_comm ((y _).entry x.1)]
  exact he.swap hv (hz _) (hy _) (hi _) (ho _)

theorem Screen.numerator_close (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hf : Moderate f) (hf' : Inside (innerBox r i) f) (d : ι →₀ ℕ) :
    Close (fun n => numerator (w n) (S n) (f n) d)
      (fun n => convolve (surface (y n) (S n)) (numerator (z n) (middleBox i n) (f n)) d) := by
  have hx (n : ℕ) := split_numerator (w n) (y n) (z n) (S n) (f n) (h n) d
  simp_rw [hx]
  exact Close.sum (antidiagonal d)
    (fun x => observe e S (productSeq (productSeq (fun n => (z n).entry x.2) f)
      (fun n => (y n).entry x.1)))
    (fun x => productSeq (observe e S (fun n => (y n).entry x.1))
      (observe e (middleBox i) (productSeq (fun n => (z n).entry x.2) f)))
    (fun _ _ => he.swap hv ((hz _).product hf) (hy _) ((hi _).times hf') (ho _))

theorem Screen.divide (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hf : Moderate f) (hf' : Inside (innerBox r i) f) (d : ι →₀ ℕ) :
    Close (response w S f d) (response z (middleBox i) f d) :=
  cancel (v := fun n => surface (y n) (S n)) (h.bound hy hz) hz hf
    (he.denominator hv h hy hz hi ho) (he.numerator_close hv h hy hz hi ho hf hf') d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
