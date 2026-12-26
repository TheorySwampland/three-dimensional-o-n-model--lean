module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Scale

/-! Euclidean distances between insertion points and the separation
of opposite signs in an annulus of positive inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Scaling.Collision QFTInfra.Foundation

variable {x y u v : Point 2} {r : ℝ}

private theorem d_eq (x y : Point 2) :
    d x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) := by
  rw [d,radius_eq_length,dist_eq_norm]
  rfl

theorem d_pos (h : x ≠ y) : 0 < d x y := radius_pos (sub_ne_zero.mpr h)

theorem d_nonneg (x y : Point 2) : 0 ≤ d x y := Real.sqrt_nonneg _

theorem d_self (x : Point 2) : d x x = 0 := by rw [d_eq,dist_self]

theorem d_symm (x y : Point 2) : d x y = d y x := by rw [d_eq,d_eq,dist_comm]

theorem d_scale (t : ℝ) (ht : 0 < t) (x y : Point 2) :
    d (t • x) (t • y) = t * d x y := by
  rw [d,← smul_sub,Basic.radius_scale t ht,d]

theorem d_triangle (x y w : Point 2) : d x y ≤ d x w + d w y := by
  rw [d_eq,d_eq,d_eq]
  exact dist_triangle ..

theorem d_cont : Continuous (fun p : Point 2 × Point 2 => d p.1 p.2) :=
  radius_continuous.comp (continuous_fst.sub continuous_snd)

theorem Range.ne (h : Range r x y) (hr : 0 < r) : x ≠ y := by
  rintro rfl
  exact (half_pos hr).not_ge (h.1.trans_eq (d_self x))

theorem Range.symm (h : Range r x y) : Range r y x := by
  rwa [Range,d_symm]

theorem Span.cross (h : Span r x y u v) (hr : 0 < r) : Cross x y u v :=
  ⟨h.1.ne hr,h.2.1.ne hr,h.2.2.1.ne hr,h.2.2.2.ne hr⟩

theorem Span.swap (h : Span r x y u v) : Span r u v x y :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
