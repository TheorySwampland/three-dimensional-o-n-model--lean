module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The local propagation cost grows cubically in the scale ratio.
The number of selected midpoint offsets absorbs this growth
before the contraction constants are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas

def budget (C κ : ℝ) := max C (C/κ)

def rate (n : ℕ) (τ a : ℝ) (z : Space) (x : Cell n) := τ * dist x.center z / a

variable {n b : ℕ} {c κ C τ a : ℝ}
    {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Choice.pays (p : Choice b c κ) (hk : 0 < κ) (hc : 1 ≤ C) :
    C*b^3 ≤ Fintype.card ↥p.S * budget C κ := by
  rw [Fintype.card_coe]
  have hc' := zero_le_one.trans hc
  exact le_trans (le_of_eq (by field_simp : C*b^3 = κ*b^3*(C/κ)))
    (mul_le_mul p.count (le_max_right ..) (by positivity) (Nat.cast_nonneg _))

structure Placement (Q : V →L[ℝ] (Cell n → E)) (T : (Cell (n*b) → E) →L[ℝ] V)
    (put : (Cell n → W) →L[ℝ] V) (p : Choice b c κ) (C : ℝ) where
  read : Cell n → W →L[ℝ] E
  moved : Cell n → Cell.Digit b → E →L[ℝ] W
  scale : E ≃L[ℝ] E
  output : ‖put‖ ≤ C
  localize : ∀ x y, Q (put x) y = read y (x y)
  sum : ∀ x, T (place (p.pick n) x) =
    put fun y => ∑ i : ↥p.S, moved y i.val (scale (x y i))
  bounded : ∀ y i, ‖moved y i‖ ≤ C
  close : ∀ (y : Cell n) (i : Cell.Digit b), dist (y.child i).center y.center ≤ c/n →
    ‖1 - (read y).comp (moved y i)‖ ≤ 1/2
  inverse : ∀ x, ‖scale.symm x‖ ≤ C*b^3*‖x‖

theorem Placement.back {Q : V →L[ℝ] (Cell n → E)} {T : (Cell (n*b) → E) →L[ℝ] V}
    {put : (Cell n → W) →L[ℝ] V} {p : Choice b c κ} (h : Placement Q T put p C)
    (hk : 0 < κ) (hc : 1 ≤ C) (ha : 0 < a) (hτ : 0 ≤ τ) (ht : τ ≤ log 2)
    (hx : c/n ≤ a) (P : Space → V ≃L[ℝ] V)
    (hw : ∀ z x, P z (put x) = put (Locality.weight (rate n τ a z) x)) :
    Nonempty (Back Q T (rate (n*b) τ a) (rate n τ a) P (4*(budget C κ)^2)) := by
  let : Nonempty ↥p.S := p.nonempty.to_subtype
  have he : C ≤ budget C κ := le_max_left ..
  let row : Row Q T (p.pick n) put (budget C κ) :=
    ⟨h.read,fun y i => h.moved y i.val,h.scale,h.localize,h.sum,
      fun y i => (h.bounded y i.val).trans he,fun y i => h.close y i.val (p.close y i),
      fun x => (h.inverse x).trans (mul_le_mul_of_nonneg_right (p.pays hk hc) (norm_nonneg _))⟩
  exact row.back (hc.trans he) (h.output.trans he) _ _ _ (p.weight ha hτ ht hx) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
