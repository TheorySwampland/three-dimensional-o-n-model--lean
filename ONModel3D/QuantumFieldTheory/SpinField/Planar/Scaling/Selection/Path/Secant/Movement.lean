module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Cancel

/-! The secant and the translated derivative retain the true displacement
at the origin. The Taylor truncations use only finite Cauchy products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {φ : Family ι X E} {u : Family ι X X}

def derivative (φ : Family ι X E) : Family ι X (X →L[ℝ] E) :=
  fun t => (φ t).derivSeries

def slope (φ : Family ι X E) (u : Family ι X X) (w : ι → ℝ) : Family ι X (X →L[ℝ] E) :=
  derivative φ + Series.apply (realize (coefficient φ u) w) u

def shift (φ : Family ι X E) (u : Family ι X X) (w : ι → ℝ) : Family ι X E :=
  φ + Series.apply (slope φ u w) u

def increment (φ : Family ι X E) (u : Family ι X X) (m : ℕ) : Family ι X E :=
  Series.apply (derivative φ + Series.apply (finiteSum (coefficient φ u) m) u) u

theorem apply_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Family ι X (F →L[ℝ] E)} {p : Family ι X F}
    (ha : BoundedCoeff l A) (hp : BoundedCoeff l p) : BoundedCoeff l (Series.apply A p) :=
  bounded (ContinuousLinearMap.id ℝ (F →L[ℝ] E)) ha hp

variable [CompleteSpace E] (hφ : BoundedCoeff l φ) (hu : Order l w 1 u)
    (hw : Tendsto w l (𝓝 0))

include hφ hu hw

theorem slope_bound : BoundedCoeff l (slope φ u w) :=
  bounded_add (bounded_deriv hφ) (apply_bounded
    (bounded_realize (coefficient_order hφ hu hw) hw) (hu.bounded hw))

theorem shift_bound : BoundedCoeff l (shift φ u w) :=
  bounded_add hφ (apply_bounded (slope_bound hφ hu hw) (hu.bounded hw))

theorem slope_modulo : Modulo l w u (slope φ u w) (derivative φ) := by
  refine ⟨realize (coefficient φ u) w, bounded_realize (coefficient_order hφ hu hw) hw, ?_⟩
  rw [slope, add_sub_cancel_left]
  exact Close.refl _

theorem shift_modulo : Modulo l w u (shift φ u w) φ := by
  refine ⟨slope φ u w, slope_bound hφ hu hw, ?_⟩
  rw [shift, add_sub_cancel_left]
  exact Close.refl _

theorem shift_derivative : Modulo l w u (shift (derivative φ) u w) (derivative φ) :=
  shift_modulo (bounded_deriv hφ) hu hw

theorem represents_increment :
    Represents l w (Series.apply (slope φ u w) u) (increment φ u) :=
  (((represents_realize (coefficient_order hφ hu hw) hw).evaluate
    (hu.bounded hw)).add (derivative φ)).evaluate (hu.bounded hw)

theorem factor {g : Family ι X E} (hn : ∀ᶠ t in l, 0 ≤ w t)
    (hg : Represents l w g (increment φ u)) : Factor l w g u (slope φ u w) :=
  (factor_iff_close hn).mpr ⟨slope_bound hφ hu hw, hg.close (represents_increment hφ hu hw)⟩

theorem origin_limit (hn : ∀ᶠ t in l, 0 ≤ w t)
    (h₀ : (fun t => origin (u t)) =O[l] w) :
    Tendsto (fun t => origin (slope φ u w t) - origin ((φ t).derivSeries)) l (𝓝 0) :=
  (slope_modulo hφ hu hw).origin_limit hn hw (h₀.trans_tendsto hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
end
