module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra.Definition

/-! A connected posterior coefficient stays on the observation set.
Its two finite sums preserve growth estimates and rapid agreement,
so both insertions can be varied before taking the lattice limit. -/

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

open Restart.Layer (potential_moderate)

open MvPowerSeries

variable [DecidableEq ι] {f g f' g' : ℕ → regular hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {w w' : ℕ → Density ι e}

theorem covariance_sum (T : (ι →₀ ℕ) → Module.End ℝ (regular hk))
    (f : regular hk) (d : ι →₀ ℕ) {I : Type*} (U : Finset I) (g : I → regular hk) :
    covariance T f (∑ i ∈ U, g i) d = ∑ i ∈ U, covariance T f (g i) d := by
  have mul_sum (f : regular hk) (g : I → regular hk) :
      times f (∑ i ∈ U, g i) = ∑ i ∈ U, times f (g i) :=
    map_sum (multiply f) _ _
  simp only [covariance,convolve,mul_sum,map_sum,sum_sub_distrib]
  exact congrArg (_ - ·) (sum_comm ..)

theorem bracket_supported (w : Density ι e) (S : Finset Site) (f g : regular hk)
    (d : ι →₀ ℕ) : Supported S (covariance (evaluation w S) f g d) :=
  (supported_read w S (times f g) d).sub (Supported.sum (antidiagonal d)
    (fun a => times (read w S f a.1) (read w S g a.2))
    (fun _ _ => (supported_read ..).times (supported_read ..)))

theorem bracket_moderate (S : ℕ → Finset Site) (hw : RowBound w)
    (hf : Moderate f) (hg : Moderate g) (d : ι →₀ ℕ) :
    Moderate (bracket w S f g d) :=
  (moderate_response S hw (hf.product hg) d).sub
    (Moderate.sum (antidiagonal d) (fun a =>
      productSeq (response w S f a.1) (response w S g a.2))
        (fun _ _ => (moderate_response S hw hf _).product (moderate_response S hw hg _)))

theorem bracket_close (S : ℕ → Finset Site) (hw : RowBound w)
    (hf : Moderate f) (hg : Moderate g)
    (hw' : ∀ d, Close (fun n => (w n).entry d) (fun n => (w' n).entry d))
    (hf' : Close f f') (hg' : Close g g') (d : ι →₀ ℕ) :
    Close (bracket w S f g d) (bracket w' S f' g' d) :=
  (close_response S hw (hf.product hg) hw' (hf'.product hg' hf hg) d).sub
    (Close.sum (antidiagonal d)
      (fun a => productSeq (response w S f a.1) (response w S g a.2))
      (fun a => productSeq (response w' S f' a.1) (response w' S g' a.2))
      (fun _ _ => (close_response S hw hf hw' hf' _).product (close_response S hw hg hw' hg' _)
        (moderate_response S hw hf _) (moderate_response S hw hg _)))

theorem bracket_limit (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) (f g : regular hk) (d : ι →₀ ℕ) :
    Close (bracket (finiteWeights e h h₀) cubes.box (fun _ => f) (fun _ => g) d)
      (fun _ => covariance T f g d) := by
  have hc (v : regular hk) := he.close_input hh hT (Close.refl (fun _ => v))
  have hm (v : regular hk) (a : ι →₀ ℕ) := (hc v a).moderate (Moderate.const _)
  let w := finiteWeights e h h₀
  exact (hc (times f g) d).sub (Close.sum (antidiagonal d)
    (fun a => productSeq (response w cubes.box (fun _ => f) a.1)
      (response w cubes.box (fun _ => g) a.2))
    (fun a => productSeq (fun _ => T a.1 f) (fun _ => T a.2 g))
    (fun a _ => (hc f _).product (hc g _) (hm f _) (hm g _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
