module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Input
import Mathlib.Algebra.QuadraticDiscriminant

/-! The weighted visit count and its second moment. This is
`switch/window.md` (3) with the total bridge mass in place of the mass
hitting the window, the version used in `non-gaussianity/thin/jump.md`.
The two orders need not have equal pointwise densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

variable {I : Type} {K B : I → I → ℝ} {i j : I}

/-- A nonnegative weighted second-moment bound, in the original direction
of the kernel. The support is a finite set, including possibly no sites. -/
def Weighted (K : I → I → ℝ) (i j : I) : Prop :=
  ∀ (s : Finset I) (w : I → ℝ), (∀ x ∈ s, 0 ≤ w x) →
    (∑ x ∈ s, w x * (K i x * K x j)) ^ 2 ≤
      4 * K i j * ∑ x ∈ s, ∑ y ∈ s, w x * w y * (K i x * K x y * K y j)

/-- The square of the visit count shifted by a constant has nonnegative
integral. This form avoids any division by the mass of the bridge. -/
def Variance (K : I → I → ℝ) (i j : I) (B : I → I → ℝ) : Prop :=
  ∀ (s : Finset I) (w : I → ℝ) (t : ℝ),
    0 ≤ K i j * (t*t) + (-2 * ∑ x ∈ s, w x * (K i x * K x j)) * t +
      ∑ x ∈ s, ∑ y ∈ s, w x * w y * B x y

theorem Variance.schwarz (h : Variance K i j B) (s : Finset I) (w : I → ℝ) :
    (∑ x ∈ s, w x * (K i x * K x j)) ^ 2 ≤
      K i j * ∑ x ∈ s, ∑ y ∈ s, w x * w y * B x y := by
  have he := discrim_le_zero (h s w)
  unfold discrim at he
  linarith only [he]

theorem second_le (hB : ∀ x y, B x y ≤ 2 * (K i x * K x y * K y j +
    K i y * K y x * K x j)) (s : Finset I) (w : I → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, ∑ y ∈ s, w x * w y * B x y) ≤
      4 * ∑ x ∈ s, ∑ y ∈ s, w x * w y * (K i x * K x y * K y j) := by
  let f (x y : I) := w x * w y * (K i x * K x y * K y j)
  have ht (x : I) (hx : x ∈ s) (y : I) (hy : y ∈ s) :
      w x * w y * B x y ≤ 2 * f x y + 2 * f y x := by
    refine (mul_le_mul_of_nonneg_left (hB x y) (mul_nonneg (hw x hx) (hw y hy))).trans_eq ?_
    unfold f
    ring
  have he : (∑ x ∈ s, ∑ y ∈ s, f y x) = ∑ x ∈ s, ∑ y ∈ s, f x y := Finset.sum_comm
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (ht x hx)).trans_eq ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,he]
  change _ = 4 * ∑ x ∈ s, ∑ y ∈ s, f x y
  ring

theorem Variance.weighted (h : Variance K i j B) (hn : 0 ≤ K i j)
    (hB : ∀ x y, B x y ≤ 2 * (K i x * K x y * K y j + K i y * K y x * K x j)) :
    Weighted K i j := by
  intro s w hw
  refine (h.schwarz s w).trans ((mul_le_mul_of_nonneg_left (second_le hB s w hw) hn).trans_eq ?_)
  ring

theorem Exposed.weighted (hg : Exposed K i j B) (hk : ∀ a b, 0 ≤ K a b)
    (hd : ∀ a, K a a = 1) (hb : ∀ x y, B x y ≤ K i x * K x j)
    (hv : Variance K i j B) : Weighted K i j :=
  hv.weighted (hk i j) (hg.two hk hd hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
