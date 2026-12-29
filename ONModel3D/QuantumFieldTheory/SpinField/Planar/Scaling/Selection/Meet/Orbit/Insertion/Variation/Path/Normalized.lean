module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Marker

/-! At each finite observation set the normalized path derivative is
the sum of all directional covariances of complementary orders. -/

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

theorem normalized_velocity (hw : ∀ d, Radial d.degree (fun s => (w s).entry d))
    (t : ℝ) (v : Row ι hk)
    (hv : ∀ a, velocity (fun s => (w s).entry a) t = convolve v (w t).entry a)
    (S : Finset Site) (f : regular hk) (d : ι →₀ ℕ) :
    velocity (fun s => read (w s) S f d) t =
      ∑ a ∈ antidiagonal d, covariance (evaluation (w t) S) f (v a.1) a.2 := by
  let T := evaluation (w t) S
  let z : regular hk := ⟨_,regular_one e⟩
  let W := surface (w t) S
  have hs : (fun a => finite_step e S (velocity (fun s => (w s).entry a) t)) =
      convolve W (insertions T z v) := by
    funext a
    rw [hv]
    exact ((insertions_identity (w t) S v z a).trans
      (congrArg (finite_step e S) (times_unit e _))).symm
  have hn : (fun a => finite_step e S (times (velocity (fun s => (w s).entry a) t) f)) =
      convolve W (insertions T f v) := by
    funext a
    rw [hv]
    exact (insertions_identity (w t) S v f a).symm
  have h := differentiated hw S f t
  rw [hs,hn] at h
  have hi := solve (w t) S f (insertions T z v) (insertions T f v)
    (fun a => velocity (fun s => read (w s) S f a) t) h
  have hr : convolve (insertions T z v) (read (w t) S f) d =
      ∑ a ∈ antidiagonal d, convolve (fun b => T b f) (fun b => T b (v a.1)) a.2 :=
    insertions_product e T f v d
  have hd := congrFun hi d
  rw [Pi.sub_apply,hr,insertions,← sum_sub_distrib] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
