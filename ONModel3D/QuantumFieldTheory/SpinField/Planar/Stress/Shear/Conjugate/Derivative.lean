module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate.Track
import Mathlib.Tactic.Module

/-! Infinitesimal conjugacy of the radial generator on finite point
words. All pairs in the differentiated identity stay in the open
domain of distinct nonzero interior points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

theorem image_deriv (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (hx : Good x) (ha : Avoids j t x) (l : Fin n → Fin 2) :
    HasDerivAt (fun s => image G Δ j t l (track j t x s))
      (stretch t • (jac Δ j t x • D G Δ l (shift j t ∘ x)) -
        scalar Δ j t x • image G Δ j t l x) 0 := by
  have hs : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) (shift j t ∘ x))
      (shift j t ∘ track j t x 0) := by
    rw [track_zero]
    exact state_deriv hc l (shift_good ht hx ha)
  have hd := hs.comp_hasDerivAt 0 (f := fun s => shift j t ∘ track j t x s)
    (track_shift ht hx j)
  refine ((track_jac ht hx j Δ).smul hd).congr_deriv ?_
  rw [track_zero, map_smul, Function.comp_apply, track_zero, D, image]
  module

theorem state_motion (hc : G.IsConformal (fun _ => Δ))
    (hx : Good x) (l : Fin n → Fin 2) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => state G Δ l (track j t x s))
      ((1 + t ^ 2) • D G Δ l x - t • (P G Δ l x j + K G Δ l x j) -
        scalar Δ j t x • state G Δ l x) 0 := by
  refine (through (state_deriv hc l hx).differentiableAt (speed j t x)).congr_deriv ?_
  rw [speed, map_sub, map_smul, map_smul, map_add, scalar, D, P, K]
  module

theorem conjugate (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < stretch t)
    (hx : Good x) (ha : Avoids j t x) (hy : Good y) (hb : Avoids j t y)
    (l : Fin n → Fin 2) (r : Fin m → Fin 2) :
    stretch t * (jac Δ j t x * jac Δ j t y *
      ⟪state G Δ l (shift j t ∘ x), D G Δ r (shift j t ∘ y)⟫) =
    (1 + t ^ 2) * ⟪state G Δ l x, D G Δ r y⟫ -
      t * (⟪state G Δ l x, P G Δ r y j⟫ + ⟪state G Δ l x, K G Δ r y j⟫) := by
  have h₁ := (hasDerivAt_const (0 : ℝ) (image G Δ j t l x)).inner ℝ
    (image_deriv hc ht hy hb r)
  have h₂ := (hasDerivAt_const (0 : ℝ) (state G Δ l x)).inner ℝ
    (state_motion hc hy r j t)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [track_valid hy hb] with s hs
    exact inner_image hc ht hx ha hs.1 hs.2 l r))
  simp only [inner_zero_left, add_zero, inner_sub_right, inner_add_right, real_inner_smul_right,
    inner_image hc ht hx ha hy hb] at he
  rw [image, real_inner_smul_left] at he
  linarith only [he]

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
