module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion

/-! Apply the vacant shell comparison with a marked test on each
side. Each marked numerator may have zero constant term, so only
the original density is used when taking a quotient. -/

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

theorem convolve_comm (u v : Row ι hk) : convolve u v = convolve v u := by
  funext d
  exact (Finsupp.sum_antidiagonal_swap d (fun a b => times (u a) (v b))).trans
    (sum_congr rfl fun _ _ => times_comm ..)

theorem distant (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hg : Moderate g) (hg' : Away i g) (d : ι →₀ ℕ) :
    Close (fun n => numerator (w n) (S n) (g n) d)
      (fun n => convolve (numerator (y n) (S n) (g n)) (surface (z n) (middleBox i n)) d) := by
  have hx (n : ℕ) := split_numerator (w n) (y n) (z n) (S n) (g n) (h n) d
  simp_rw [hx,times_assoc,times_comm (g _)]
  exact Close.sum (antidiagonal d)
    (fun x => observe e S (productSeq (fun n => (z n).entry x.2)
      (productSeq (fun n => (y n).entry x.1) g)))
    (fun x => productSeq (observe e S (productSeq (fun n => (y n).entry x.1) g))
      (observe e (middleBox i) (fun n => (z n).entry x.2)))
    (fun _ _ => he.swap hv (hz _) ((hy _).product hg) (hi _) ((ho _).times hg'))

theorem paired (he : Screen e) (hv : Fits i S)
    (h : Factors w y z) (hy : RowBound y) (hz : RowBound z)
    (hi : RowSupport z (innerBox r i)) (ho : RowAway y i)
    (hf : Moderate f) (hf' : Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : Away i g) (d : ι →₀ ℕ) :
    Close (fun n => numerator (w n) (S n) (times (f n) (g n)) d)
      (fun n => convolve (numerator (y n) (S n) (g n))
        (numerator (z n) (middleBox i n) (f n)) d) := by
  have hx (n : ℕ) := split_numerator (w n) (y n) (z n) (S n) (times (f n) (g n)) (h n) d
  have ht (a b c t : regular hk) :
      times (times a (times b c)) t = times (times a b) (times t c) := by
    rw [← times_assoc,times_assoc _ c _,times_comm c]
  simp_rw [hx,ht]
  exact Close.sum (antidiagonal d)
    (fun x => observe e S (productSeq (productSeq (fun n => (z n).entry x.2) f)
      (productSeq (fun n => (y n).entry x.1) g)))
    (fun x => productSeq (observe e S (productSeq (fun n => (y n).entry x.1) g))
      (observe e (middleBox i) (productSeq (fun n => (z n).entry x.2) f)))
    (fun _ _ => he.swap hv ((hz _).product hf) ((hy _).product hg)
      ((hi _).times hf') ((ho _).times hg'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
