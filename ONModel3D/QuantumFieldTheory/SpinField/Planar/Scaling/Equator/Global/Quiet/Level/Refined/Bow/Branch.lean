module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Leg
import Mathlib.Tactic.Linarith

/-! Prices for the four pairs at a branch and the three
comparisons at the end of the subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set Filter MeasureTheory

def portion (F : Readout) (h : ℝ) (k j i : ℕ) (z : ℝ × ℝ) :=
  budget (F z) z (pitch h k z.1) (mark j i) (mark j (i+1))

def expense (F : Readout) (h : ℝ) (k j i : ℕ)
    (X Y : ℝ × ℝ → ℝ → ℝ → ℝ → ℝ → Set ℂ) (z : ℝ × ℝ) :=
  let d := pitch h k z.1
  let a := mark j i
  let b := mark (j+1) (2*i+1)
  let c := mark j (i+1)
  defect (F z) (X z d a b c) (Y z d a b c)

structure Branch (F : Readout) (h : ℝ) (k j i : ℕ) (C : ℝ) : Prop where
  outer : Bounds C (expense F h k j i (fun z d a b _ => upper z d a b)
    (fun z d _ b c => upper z d b c))
  inner : Bounds C (expense F h k j i (fun z d a b _ => lower z d a b)
    (fun z d _ b c => lower z d b c))
  ends : Bounds C (expense F h k j i (fun z d a b _ => join z d a b)
    (fun z d _ b c => join z d b c))
  center : Bounds C (expense F h k j i (fun z d _ b _ => cap z d b)
    (fun z d a _ c => join z d a c))

variable {F : Readout} {h C : ℝ} {k j i : ℕ}

theorem Branch.bound (H : Branch F h k j i C) :
    Bounds (4*C) fun z => portion F h k j i z - portion F h k (j+1) (2*i) z -
      portion F h k (j+1) (2*i+1) z := by
  refine (((H.outer.neg.add H.inner).add H.ends).sub H.center).weaken
    (show C+C+C+C ≤ 4*C by linarith) |>.congr fun z _ => ?_
  have hm : mark (j+1) (2*i+1) - mark j i = mark j (i+1) - mark (j+1) (2*i+1) := by
    rw [← even i j,← next i j,width,width]
  have hu := half i j
  simp only [portion,even,next]
  exact split _ (sub_nonneg.mp (hm.symm ▸ hu.1.le : 0 ≤ mark (j+1) (2*i+1) - mark j i))
    (sub_nonneg.mp hu.1.le) hm hu

structure Leaf (F : Readout) (h : ℝ) (k i : ℕ) (A B : ℝ) : Prop where
  outer : Bounds A fun z =>
    let d := pitch h k z.1
    F z (upper z d (mark k i) (mark k (i+1))) - F z (join z d (mark k i) (mark k (i+1)))
  inner : Bounds A fun z =>
    let d := pitch h k z.1
    F z (lower z d (mark k i) (mark k (i+1))) -
      F z (cap z d (mark k i) ∩ cap z d (mark k (i+1)))
  ends : Bounds B fun z =>
    let d := pitch h k z.1
    defect (F z) (cap z d (mark k i)) (cap z d (mark k (i+1)))

theorem Leaf.bound {A B : ℝ} (H : Leaf F h k i A B)
    (he : Same (fun z => rise (F z) z (pitch h k z.1) (mark k i) (mark k (i+1)))
      (straightAt F h k)) :
    Bounds (A+A+B) fun z => portion F h k k i z - straightAt F h k z := by
  refine ((H.outer.sub H.inner).add H.ends).replace fun θ ht => ?_
  filter_upwards [he θ ht] with r hh hr
  rw [← hh hr]
  exact end_error _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
