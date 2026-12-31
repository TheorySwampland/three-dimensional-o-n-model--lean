module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Pair
import Mathlib.Tactic.Abel

/-! Split the posterior residual into the linear defect, all paired
homogeneous sources, and the single last signed-law term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Dual (reading)
open Actual.Update.Power (update)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s m d : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

theorem read_add (H : Layers A) (F G : Reverse.Row A s) (d : ℕ) :
    reading hc hq d H (F+G) = reading hc hq d H F + reading hc hq d H G := rfl

theorem residual (h : K.push q = z) (n : ℕ) (H : Layers A) (F G : Reverse.Row A s) :
    F - reading hc hq 0 H G - reading hc hq 1 H (average hz s) -
        (∑ i ∈ range n, update hc hq hz s (i+1) (H,G)).2 =
      gap hc hq (n+1) H (average hq s+F) (average hz s+G) + reading hc hq (n+1) H G := by
  have h₀ : reading hc hq 0 H (average hz s) = average hq s := response_base hc hq hz h s H
  induction n with
  | zero =>
    simp only [gap,range_zero,sum_empty,Prod.snd_zero,sum_range_succ,read_add,h₀]
    abel
  | succ n ih =>
    rw [sum_range_succ,Prod.snd_add,sub_add_eq_sub_sub,ih]
    conv_rhs => rw [gap,sum_range_succ,read_add]
    rw [gap]
    change _ - (reading hc hq (n+1) H G + reading hc hq (n+1+1) H (average hz s)) = _
    abel

variable {κ : ℝ} {Q : ℕ → Letters A} (hκ : 0 < κ) (hQ : ∀ j, Lower (Q j) κ)

theorem defect (n j : ℕ) (h : K.push (Q j) = Q (j+1))
    (V : ℕ → Layers A) (F : ℕ → Reverse.Row A s) :
    let a := positive (hQ j) hκ
    let b := positive (hQ (j+1)) hκ
    Interior.defect hc hκ hQ F V j -
        (∑ i ∈ range n, update hc a b s (i+1) (V j,F (j+1))).2 =
      gap hc a (n+1) (V j) (average a s+F j) (average b s+F (j+1)) +
        reading hc a (n+1) (V j) (F (j+1)) := by
  intro a b
  have he : reading hc a 0 (V j) (F (j+1)) =
      (F (j+1)).comp (Reverse.predict hc hκ hQ s j) := by
    apply LinearMap.ext
    intro f
    rw [Dual.reading_apply,posterior_zero]
    rfl
  have h₁ : reading hc a 1 (V j) (average b s) = Interior.charge hc hκ hQ s V j :=
    response_charge hc hκ hQ s j h V
  rw [Interior.defect,← he,← h₁]
  exact residual hc a b h n _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
