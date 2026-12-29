module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Average

/-! # Contraction under a finite conditional average -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Finset
variable {X K : Type*} [Fintype X] [DecidableEq K]

theorem mean_sub (f : X → K) (w g h : X → ℝ) (k : K) :
    mean f w (fun x => g x - h x) k = mean f w g k - mean f w h k := by
  simp only [mean, weighted, smul_eq_mul, mul_sub, sum_sub_distrib]

theorem mean_contract [Fintype K] {f : X → K} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (g : X → ℝ) :
    (∑ x, w x * |mean f w g (f x)|) ≤ ∑ x, w x * |g x| := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => w x * |mean f w g (f x)|),
    ← Finset.sum_fiberwise Finset.univ f (fun x => w x * |g x|)]
  apply sum_le_sum
  intro k _
  change (∑ x ∈ fiber f k, w x * |mean f w g (f x)|) ≤ ∑ x ∈ fiber f k, w x * |g x|
  have he : (∑ x ∈ fiber f k, w x * |mean f w g (f x)|) = mass f w k * |mean f w g k| := by
    rw [mass, sum_mul]
    exact sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]
  rw [he]
  simpa only [sub_zero] using mean_center hw g 0 k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
