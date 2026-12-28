module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Movement

/-! Compare evaluation of formal products to ordinary evaluation of the
same truncated multilinear maps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ι}
    {p : Family ι X F} {A : Family ι X (F →L[ℝ] G)} {y : ι → X} {m : ℕ}

theorem linear_jet (L : F →L[ℝ] G) (p : Family ι X F) (m : ℕ) (y : ι → X) (s : ι) :
    jet (fun i => L.compFormalMultilinearSeries (p i)) m y s = L (jet p m y s) := by
  simp only [jet, FormalMultilinearSeries.partialSum, map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem action (hA : BoundedCoeff l A) (hp : BoundedCoeff l p)
    (hy : Tendsto y l (𝓝 0)) (m : ℕ) :
    (fun s => jet (Series.apply A p) m y s - jet A m y s (jet p m y s))
      =O[l] fun s => ‖y s‖ ^ (m+1) := by
  refine (hA.product hp hy m).neg_left.congr_left fun s => ?_
  rw [neg_sub]
  congr 1
  exact sum_congr rfl fun _ _ => (Series.apply_diag _ _ _ _ _).symm

theorem action_at (hA : BoundedCoeff l A) (hp : BoundedCoeff l p)
    (hy : Tendsto y l (𝓝 0)) {L : ι → F →L[ℝ] G}
    (he : (fun s => jet A m y s - L s) =O[l] fun s => ‖y s‖ ^ (m+1)) :
    (fun s => jet (Series.apply A p) m y s - L s (jet p m y s))
      =O[l] fun s => ‖y s‖ ^ (m+1) := by
  have h := apply_bound he (hp.jet_le hy m)
  simp only [mul_one, sub_apply] at h
  exact ((action hA hp hy m).add h).congr_left fun _ => sub_add_sub_cancel _ _ _

theorem diagonal_bound {n : ℕ} {L : ι → X [×n]→L[ℝ] E} {z : ι → X} {r : ι → ℝ}
    (h : L =O[l] r) (hz : z =O[l] fun _ => (1 : ℝ)) :
    (fun s => L s (fun _ => z s)) =O[l] r := by
  have he (s : ι) : ‖L s (fun _ => z s)‖ ≤ ‖L s‖ * ‖z s‖ ^ n := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (L s).le_opNorm (fun _ => z s)
  refine (IsBigO.of_norm_le he).trans ?_
  simpa only [one_pow, mul_one] using h.norm_left.mul (hz.norm_left.pow n)

theorem split_diag {n : ℕ} (L : X [×n+1]→L[ℝ] E) (x : X) :
    split (X := X) (E := E) n L x (fun _ => x) = L (fun _ => x) := by
  change L (Fin.cons x (fun _ : Fin n => x)) = _
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem lastTwo_diag (L : X [×2]→L[ℝ] E) (x : X) :
    lastTwo (X := X) (E := E) L x x = L (fun _ => x) :=
  split_diag L x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
