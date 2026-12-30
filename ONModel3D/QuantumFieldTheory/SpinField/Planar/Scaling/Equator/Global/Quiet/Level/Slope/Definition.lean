module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith

/-! First order response of a disk to a change of its boundary profile.
The response is monotone, invariant under rotations, affine under a change
of the radius and blind to a small displacement of the centre. For two
additions separated by two gaps it is supermodular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

/-- The profile seen after a rotation. -/
def turned (c : Circle) (f : C(Circle, ℝ)) : C(Circle, ℝ) :=
  ⟨fun z => f (c*z),by fun_prop⟩

/-- The profile of a displacement of the centre. -/
def tilt (v : ℂ) : C(Circle, ℝ) :=
  ⟨fun z => (v * (z:ℂ)).re,by fun_prop⟩

/-- A first order response with radial derivative a. -/
structure Slope (A : C(Circle, ℝ) → ℝ) (a : ℝ) : Prop where
  zero : A 0 = 0
  mono : Monotone A
  turn : ∀ c f, A (turned c f) = A f
  shift : ∀ f (c : ℝ), A (f + ContinuousMap.const _ c) = A f + c * a
  move : ∀ f v, A (f + tilt v) = A f
  super : ∀ (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ), r < s → 0 ≤ f → 0 ≤ g →
    (∀ w, r < dist w z → f w = 0) → (∀ w, dist w z < s → g w = 0) →
      A (u+f) + A (u+g) ≤ A (u+f+g) + A u

namespace Slope

variable {A : C(Circle, ℝ) → ℝ} {a ε : ℝ} {f g : C(Circle, ℝ)}

theorem nonneg (h : Slope A a) : 0 ≤ a := by
  have hs := h.shift 0 1
  have hm := h.mono (show (0 : C(Circle, ℝ)) ≤ 0 + ContinuousMap.const _ 1 from fun _ => by
    rw [zero_add]
    exact zero_le_one)
  rw [hs, one_mul] at hm
  linarith only [hm]

/-- A small uniform change of the profile costs at most its size. -/
theorem close (h : Slope A a) (hf : ∀ z, f z ≤ g z + ε) : A f ≤ A g + ε * a := by
  rw [← h.shift]
  exact h.mono hf

/-- A paraboloid around any point is a change of radius and centre. -/
theorem bowl (h : Slope A a) (B : ℝ) (z : Circle) {w : C(Circle, ℝ)}
    (hw : ∀ x, w x = B * dist x z ^ 2) : A (f+w) = A f + 2 * B * a := by
  have he : f + w = f + tilt (-(2*B : ℝ) * (starRingEnd ℂ) (z:ℂ)) + ContinuousMap.const _ (2*B) := by
    ext x
    have hx : Complex.normSq (x:ℂ) = 1 := Circle.normSq_coe x
    have hz : Complex.normSq (z:ℂ) = 1 := Circle.normSq_coe z
    have hd : dist x z ^ 2 = Complex.normSq ((x:ℂ) - z) := by
      rw [← Complex.sq_norm, ← Complex.dist_eq]
      rfl
    rw [Complex.normSq_apply] at hx hz
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.add_apply, hw, hd,
      Complex.normSq_apply, ContinuousMap.const_apply]
    change _ = f x + (-(2*B : ℝ) * (starRingEnd ℂ) (z:ℂ) * (x:ℂ)).re + 2*B
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    linear_combination B * hx + B * hz
  rw [he, h.shift, h.move]

end Slope
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
