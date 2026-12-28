module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Action

/-! Contraction of a Taylor coefficient, followed by evaluation of the
remaining polynomial in the independent variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {u : Family ι X X} {y : ι → X} {m n : ℕ}

private theorem bounded_action {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : Family ι X F} (L : F →L[ℝ] X →L[ℝ] G)
    (hp : BoundedCoeff l p) (hu : BoundedCoeff l u) :
    BoundedCoeff l (Series.apply (fun t => L.compFormalMultilinearSeries (p t)) u) :=
  apply_bounded (bounded_linear L hp) hu

theorem bounded_contract {p : Family ι X (X [×n+1]→L[ℝ] E)}
    (hp : BoundedCoeff l p) (hu : BoundedCoeff l u) :
    BoundedCoeff l (contract u p) :=
  bounded_action (F := X [×n+1]→L[ℝ] E) (G := X [×n]→L[ℝ] E)
    (split (X := X) (E := E) n) hp hu

theorem contract_jet {p : Family ι X (X [×n+1]→L[ℝ] E)}
    (hp : BoundedCoeff l p) (hu : BoundedCoeff l u) (hy : Tendsto y l (𝓝 0)) (m : ℕ) :
    (fun s => jet (contract u p) m y s (fun _ => jet u m y s) -
      jet p m y s (fun _ => jet u m y s)) =O[l] fun s => ‖y s‖ ^ (m+1) := by
  have he := action (bounded_linear (split (X := X) (E := E) n) hp) hu hy m
  refine (diagonal_bound he (hu.jet_le hy m)).congr_left fun s => ?_
  rw [sub_apply, linear_jet, split_diag]
  rfl

theorem fold_jet (hu : BoundedCoeff l u) (hy : Tendsto y l (𝓝 0)) (m n : ℕ)
    {p : Family ι X (X [×n+2]→L[ℝ] E)} (hp : BoundedCoeff l p) :
    (fun s => jet (fold u n p) m y s (jet u m y s) (jet u m y s) -
      jet p m y s (fun _ => jet u m y s)) =O[l] fun s => ‖y s‖ ^ (m+1) := by
  induction n with
  | zero =>
    refine IsBigO.of_bound 0 (Eventually.of_forall fun s => ?_)
    rw [fold, linear_jet, lastTwo_diag, sub_self, norm_zero, zero_mul]
  | succ n ih =>
    refine ((ih (bounded_contract hp hu)).add (contract_jet hp hu hy m)).congr_left fun s => ?_
    rw [fold, sub_add_sub_cancel]

theorem coefficient_jet {φ : Family ι X E} (hφ : BoundedCoeff l φ)
    (hu : BoundedCoeff l u) (hy : Tendsto y l (𝓝 0)) (m n : ℕ) :
    (fun s => jet (coefficient φ u n) m y s (jet u m y s) (jet u m y s) -
      ((φ s).changeOriginSeries (n+2)).partialSum (m+1) (y s) (fun _ => jet u m y s)) =O[l]
      fun s => ‖y s‖ ^ (m+1) :=
  fold_jet hu hy m n (bounded_change hφ (n+2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
