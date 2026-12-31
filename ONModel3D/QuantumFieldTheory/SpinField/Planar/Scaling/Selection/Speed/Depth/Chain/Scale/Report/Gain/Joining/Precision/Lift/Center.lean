module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Letters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Vacuum

/-! Vacuum subtraction at each letter assignment. Summing the
new array subtracts exactly the scalar, and the extraction for the
whole partition uses the same scalar for every assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open scoped Classical

variable {X I B A : Type*} [CommRing A] [Algebra ℝ A]
    {U : I → Finset X} {G : Gas I} {s : Finset I} {c : Finset X}
    {p : X → B → A} {a w : I → ℝ} (d : ∀ i, (↥(U i) → B) → A)

def center (U : I → Finset X) (p : X → B → A) (d : ∀ i, (↥(U i) → B) → A)
    (a : I → ℝ) (i : I) (y : ↥(U i) → B) :=
  d i y - a i • ∏ x, p x.val (y x)

theorem center_sum [Fintype B] (hp : ∀ i, ∑ b, p i b = 1) (a : I → ℝ) (i : I) :
    ∑ y, center U p d a i y = (∑ y, d i y) - a i • (1:A) := by
  unfold center
  rw [sum_sub_distrib,← smul_sum,← Fintype.prod_sum (fun x : ↥(U i) => p x.val)]
  simp only [hp,prod_const_one]

omit [Algebra ℝ A] in
theorem letter_term (p : X → B → A) (t : Finset I) (x : X → B) :
    letters U c p d t x = term U c (fun i => p i (x i)) (fun i => read U d i x) t := by
  rw [letters,Pi.mul_apply,Finset.prod_apply]
  rfl

theorem read_center (p : X → B → A) (x : X → B) (a : I → ℝ) :
    (fun i => read U (center U p d a) i x) =
      reduced U (fun j => p j (x j)) (fun i => read U d i x) a := by
  funext i
  unfold reduced tile
  rw [← prod_attach (U i)]
  rfl

theorem extract_letters (h : Supports G s U c) (ha : G.Small a w s)
    (p : X → B → A) (x : X → B) :
    (∑ t ∈ G.families s, letters U c p d t x) = Real.exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
        (∏ f ∈ q, G.adjustment a f) • letters U c p (center U p d a) b x := by
  simp only [letter_term,read_center]
  exact extract h ha _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
