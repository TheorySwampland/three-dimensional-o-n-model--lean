module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Holder

/-! Replace the interior log directions by controlled approximations in a finite sum of feedbacks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet.Reading (record positive)
open Meet.Taylor (table)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s t : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ : ℝ}

def series (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (t : ℕ) (f : Word A N → ℝ) (F : ℕ → Word A (Tree.combine s r) → ℝ) : ℝ :=
  ∑ i ∈ range t, pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i) (F i)

theorem series_add (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (t : ℕ) (f : Word A N → ℝ) (F G : ℕ → Word A (Tree.combine s r) → ℝ) :
    series hc hκ hq h t f (F + G) = series hc hκ hq h t f F + series hc hκ hq h t f G := by
  simp only [series, pairing, Pi.add_apply, map_add, _root_.add_apply, sum_add_distrib]

theorem series_sub (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (t : ℕ) (f : Word A N → ℝ) (F G : ℕ → Word A (Tree.combine s r) → ℝ) :
    series hc hκ hq h t f (F - G) = series hc hκ hq h t f F - series hc hκ hq h t f G := by
  simp only [series, pairing, Pi.sub_apply, map_sub, _root_.sub_apply, sum_sub_distrib]

theorem substitute (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (hs : ∀ j < t, K.push (q j) = q (j + 1))
    {k : ℕ} (hk : 2 ≤ k)
    (hf : mixtureMoment (record (p 0) (q 0) (box N)) (Real.conjExponent (k : ℝ)) f ≤ 1)
    (g : ℕ → (↥(shell r (s / 2) s) → A) → ℝ) (F : ℕ → Word A (Tree.combine s r) → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (herr : ∀ i < t, (table (q i) (positive (hq i) hκ) (box (Tree.combine s r))).mean
      (fun x => |remove (p i) (q i) r (s / 2) s (g i) x - F i x| ^ k) ≤ E ^ k) :
    |total hc hκ hq h t p f g - series hc hκ hq h t f F| ≤ (t : ℝ) * (4 * E) := by
  let X := fun i => remove (p i) (q i) r (s / 2) s (g i)
  change |series hc hκ hq h t f X - series hc hκ hq h t f F| ≤ _
  rw [← series_sub, series]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ _i ∈ range t, 4 * E) = (t : ℝ) * (4 * E) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← hsum]
  apply sum_le_sum
  intro i hi
  have hit := mem_range.mp hi
  exact pairing_moment hc hκ hq h f hs i hit.le hk hf (X i - F i) hE (herr i hit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
