module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Derivative

/-! Absolute summability and the single-direction variation identity
also hold with any one observation omitted. -/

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

open Restart.Layer (potentialMap shiftMap)
variable [DecidableEq ι] {a d : ι →₀ ℕ} {u : Row ι hk} {v : regular hk}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
variable {i : Site}

theorem absolute_missing (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) (puncture i) T)
    (f v : regular hk) (d : ι →₀ ℕ) :
    (∀ m p, 2 ≤ p → Summable fun x =>
      Moment.size hk m p (covariance T f (shiftMap hk hh x v) d).val) ∧
      ∃ G : regular hk, HasSum (fun x => (covariance T f (shiftMap hk hh x v) d).val) G.val ∧
        Close (fun n => covariance (evaluation (finiteWeights e h h₀ n) (puncture i n))
          f (potential hk n v) d) (fun _ => G) := by
  have hz (n : ℕ) (x : Site) (hx : x ∉ box (combine n r)) :
      omitted e hh h₀ i f v d n x = 0 := by
    rw [omitted,ite_eq_right hx]
  obtain ⟨hs,G,hG,hc⟩ := series (omitted e hh h₀ i f v d)
    (fun x => covariance T f (shiftMap hk hh x v) d)
    (omitted_supported e hh h₀ i f v d) hz (missing_stable he hh hT f v d).changes
    (omitted_limit he hh hT f v d)
  exact ⟨hs,G,hG,(omitted_sum e hh h₀ i f v d).trans hc⟩

theorem derivative_missing (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0} {u₀ : u 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) (puncture i) T)
    (hU : Approaches (finiteWeights e u u₀) (puncture i) U)
    (hu : ∀ b, u b = h b + if b = a then v else 0)
    (hd : d.degree < a.degree) (f : regular hk) :
    (∀ m p, 2 ≤ p → Summable fun x =>
      Moment.size hk m p (covariance T f (shiftMap hk hh x v) d).val) ∧
    HasSum (fun x => (covariance T f (shiftMap hk hh x v) d).val)
      (U (d+a) f - T (d+a) f).val := by
  obtain ⟨hs,G,hG,hc⟩ := absolute_missing he hh hT f v d
  exact ⟨hs,(change_limit hT hU hu hd f hc).symm ▸ hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
