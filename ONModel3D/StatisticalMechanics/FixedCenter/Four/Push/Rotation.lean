module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Definition

/-! The one-site version of the full spin rotation. A one-vertex graph identifies the existing coordinate and group formulas with the single-site map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

open LayerBridge.Capacity (generator)

theorem plane_preserving (a b : Fin N) (θ : ℝ) :
    MeasurePreserving (plane a b θ) (sphereLaw N) (sphereLaw N) :=
  rotateSpin_measurePreserving ((generator a b).rotation (θ*1))

theorem plane_other (θ : ℝ) (q : Spin N) {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) :
    (plane a b θ q).val k = q.val k :=
  LayerBridge.Capacity.turn_other ha hb (fun _ : Unit => 1) θ (fun _ => q) ()

theorem plane_signed (hab : a ≠ b) (neg : Bool) (q : Spin N) :
    coord a b (plane a b (if neg then π else 0) q) = signed neg (coord a b q) := by
  have h (θ : ℝ) : (plane a b θ q).val a = cos θ * q.val a - sin θ * q.val b ∧
      (plane a b θ q).val b = sin θ * q.val a + cos θ * q.val b :=
    Rotation.pair hab θ (fun _ : Unit => q) ()
  cases neg <;> simp [coord, signed, (h _).1, (h _).2]
  ring

variable (hd : Distinct a b c d)

private def site : Graph N Unit Empty where
  u := Empty.elim
  v := Empty.elim
  β := 1
  pos := one_pos
  a := a
  b := b
  c := c
  d := d
  axes := hd

theorem rotate_preserving (θ : ℝ) :
    MeasurePreserving (rotate hd θ) (sphereLaw N) (sphereLaw N) :=
  (plane_preserving a c θ).comp (plane_preserving b d θ)

theorem measurable_rotate (θ : ℝ) : Measurable (rotate hd θ) :=
  (rotate_preserving hd θ).measurable

theorem rotate_zero (q : Spin N) : rotate hd 0 q = q :=
  congrFun (Rotation.swing_zero (site hd) (fun _ => q)) ()

theorem rotate_add (θ φ : ℝ) (q : Spin N) :
    rotate hd (θ+φ) q = rotate hd θ (rotate hd φ q) :=
  congrFun (Rotation.swing_add (site hd) θ φ (fun _ => q)) ()

theorem rotate_other (θ : ℝ) (q : Spin N) {k : Fin N} (ha : k ≠ a) (hb : k ≠ b)
    (hc : k ≠ c) (hd' : k ≠ d) : (rotate hd θ q).val k = q.val k := by
  rw [rotate, plane_other _ _ ha hc, plane_other _ _ hb hd']

theorem rotate_first (θ : ℝ) (q : Spin N) :
    coord a b (rotate hd θ q) =
      (cos θ:ℂ) * coord a b q - (sin θ:ℂ) * coord c d q :=
  Rotation.A_true (site hd) θ (fun _ => q, 0) ()

theorem rotate_second (θ : ℝ) (q : Spin N) :
    coord c d (rotate hd θ q) =
      (sin θ:ℂ) * coord a b q + (cos θ:ℂ) * coord c d q :=
  Rotation.A_false (site hd) θ (fun _ => q, 0) ()

theorem rotate_neg (θ : ℝ) (q : Spin N) : rotate hd (-θ) (rotate hd θ q) = q := by
  rw [← rotate_add, neg_add_cancel, rotate_zero]

theorem rotate_bump (θ δ : ℝ) (neg : Bool) (q : Spin N) :
    rotate hd θ (undo hd θ δ neg q) = bump hd δ neg (rotate hd θ q) := by
  rw [undo, ← rotate_add, add_neg_cancel, rotate_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
