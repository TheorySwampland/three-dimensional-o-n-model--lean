module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Omitted

/-! Agreement with the literal translation of the finite polynomial.
The outer cutoff can be any sufficiently large fixed integer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {φ : Family ι X E} {u : Family ι X X} {y : ι → X} {m n N : ℕ}

def translated (φ : Family ι X E) (u : Family ι X X) (m n : ℕ) (y : ι → X) (s : ι) : E :=
  (φ s).partialSum (n+2) (y s + jet u m y s) - (φ s).partialSum (n+2) (y s)

theorem rectangle_difference (hφ : BoundedCoeff l φ) (hu : BoundedCoeff l u)
    (h₀ : (fun t => origin (u t)) =O[l] w) (h : Small l y w) (hn : m + max m N ≤ n) :
    (fun s => rectangle φ u m n y s - translated φ u m n y s) =O[l] error y w m N := by
  simp only [rectangle, translated, difference _ (n+1), ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun j s =>
    ((φ s).changeOriginSeries (j+1)).partialSum (m+1) (y s) (fun _ => jet u m y s) -
    ((φ s).changeOriginSeries (j+1)).partialSum (n+1-j) (y s) (fun _ => jet u m y s)) ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [show n+1-j = n-j+1 by omega]
  exact tail_at (bounded_change hφ (j+1)) h (jet_scale hu h₀ h m) (by omega)

theorem increment_error (hφ : BoundedCoeff l φ) (hu : BoundedCoeff l u)
    (h₀ : (fun t => origin (u t)) =O[l] w) (h : Small l y w) (m N : ℕ) :
    ∀ᶠ n in atTop, (fun s => jet (increment φ u n) m y s - translated φ u m n y s)
      =O[l] error y w m N := by
  filter_upwards [eventually_ge_atTop (m + max m N)] with n hn
  have h₁ := (rectangle_bound hφ (Order.one hu h₀) h.speed h.displacement m n).trans
    (h.power m N)
  exact (h₁.add (rectangle_difference hφ hu h₀ h hn)).congr_left fun _ => sub_add_sub_cancel _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
end
