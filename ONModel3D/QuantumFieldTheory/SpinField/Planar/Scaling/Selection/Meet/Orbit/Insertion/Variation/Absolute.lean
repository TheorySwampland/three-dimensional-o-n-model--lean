module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series

/-! Each coefficient of the spatial covariance series is absolutely
summable in every polynomially weighted layer norm. Its regular sum
is approached rapidly by the finite conditional covariance with the
actual truncated potential. -/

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

open Restart.Layer (shiftMap)
variable [DecidableEq ι] {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem absolute (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T)
    (f v : regular hk) (d : ι →₀ ℕ) :
    (∀ m p, 2 ≤ p → Summable fun x =>
      Moment.size hk m p (covariance T f (shiftMap hk hh x v) d).val) ∧
      ∃ G : regular hk, HasSum (fun x => (covariance T f (shiftMap hk hh x v) d).val) G.val ∧
        Close (fun n => covariance (evaluation (finiteWeights e h h₀ n) (cubes.box n))
          f (potential hk n v) d) (fun _ => G) := by
  have hz (n : ℕ) (x : Site) (hx : x ∉ box (combine n r)) :
      point e hh h₀ f v d n x = 0 := by
    rw [point,ite_eq_right hx]
  obtain ⟨hS,G,hG,hc⟩ := series (point e hh h₀ f v d)
    (fun x => covariance T f (shiftMap hk hh x v) d)
    (point_supported e hh h₀ f v d) hz (point_changes he hh h₀ f v d)
    (point_limit he hh hT f v d)
  exact ⟨hS,G,hG,(point_sum e hh h₀ f v d).trans hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
