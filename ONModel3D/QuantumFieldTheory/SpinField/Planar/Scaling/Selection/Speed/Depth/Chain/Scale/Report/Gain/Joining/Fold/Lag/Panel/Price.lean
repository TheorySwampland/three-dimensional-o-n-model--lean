module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column

/-! The loss from a differentiated pullback is subexponential in the actual lag. No order above the requested scalar degree is used in the local scalar field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Filter Module WordJet PowerSeries
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x y : X} {n : ℕ} {E : ℝ}
    (b : Basis I ℝ X) (T : FormalMultilinearSeries ℝ X X)

def pullPrice (n : ℕ) : ℝ :=
  ∑ i, ∑ j ∈ range (n+1), compositionPrice T j * rightPrice b T i (n-j)

theorem pull_nonneg (n : ℕ) : 0 ≤ pullPrice b T n := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  exact mul_nonneg (composition_nonneg ..) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem pull_bound (hE : 0 ≤ E) {f : I → X → Direction}
    (hf : ∀ a i, i ≤ n → ∀ z, ‖z‖ ≤ 1 → |coeff i (f a z)| ≤ E)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |coeff n (pull b T f x y)| ≤ pullPrice b T n * E := by
  rw [pull,map_sum,pullPrice,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have he := Nat.le_of_lt_succ (mem_range.mp hj)
  have h₀ := replace_bound T hE (f := f i) (n := j) (fun r hr => hf i r (hr.trans he)) hx
  rw [abs_mul,mul_right_comm _ (rightPrice ..)]
  exact mul_le_mul h₀ (right_bound b T i _ hx hy) (abs_nonneg _)
    (mul_nonneg (composition_nonneg ..) hE)

theorem pull_difference (hE : 0 ≤ E) {f g : I → X → Direction}
    (hf : ∀ a i, i ≤ n → ∀ z, ‖z‖ ≤ 1 → |coeff i (f a z) - coeff i (g a z)| ≤ E)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |coeff n (pull b T f x y) - coeff n (pull b T g x y)| ≤ pullPrice b T n * E := by
  have he : pull b T f x y - pull b T g x y = pull b T (f-g) x y := by
    rw [pull,pull,pull,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_mul]
    exact congrArg (· * _) (replace_sub T (f i) (g i) x).symm
  rw [← map_sub,he]
  apply pull_bound b T hE _ hx hy
  simpa only [Pi.sub_apply,map_sub] using hf

open Meet.Trajectory

variable {l : Filter ℕ} {Z : ℕ → ℤ → FormalMultilinearSeries ℝ X X}

omit [FiniteDimensional ℝ X] in
theorem growth_derivative (h : Meet.Trajectory.Growth l Z) :
    Meet.Trajectory.Growth l (fun s i => (Z s i).derivSeries) := by
  have hs : Meet.Trajectory.Growth l (fun s i => (Z s i).changeOriginSeries 1) := by
    intro n
    refine mild_sum (S := univ)
      (z := fun (a : {A : Finset (Fin (1+n)) // A.card = n}) s i =>
        (Z s i).changeOriginSeriesTerm 1 n a a.property) ?_
    intro a _
    exact (h (1+n)).norm.mono (.of_forall fun s i =>
      ((Z s i).norm_changeOriginSeriesTerm 1 n a a.property).le)
  let L := (continuousMultilinearCurryFin1 ℝ X X).toContinuousLinearEquiv.toContinuousLinearMap
  intro n
  exact ((Meet.Trajectory.Mild.const l ‖L‖).mul (hs n).norm).mono (.of_forall fun s i =>
    L.norm_compContinuousMultilinearMap_le ((Z s i).changeOriginSeries 1 n))

theorem price_mild (h : Meet.Trajectory.Growth l Z) (n : ℕ) :
    Meet.Trajectory.Mild l (fun s i => pullPrice b (Z s i) n) := by
  have hs (j : ℕ) : Meet.Trajectory.Mild l (fun s i => compositionPrice (Z s i) j) := by
    refine mild_sum (S := univ) (z := fun c : Composition j => fun s i =>
      ‖(Arm.sample X c.length).restore‖ * ∏ r, ‖Z s i (c.blocksFun r)‖) ?_
    intro c _
    exact (Meet.Trajectory.Mild.const _ _).mul (mild_prod (S := univ)
      (z := fun r s i => ‖Z s i (c.blocksFun r)‖) (fun _ _ => (h _).norm))
  refine mild_sum (S := univ) (z := fun a s i =>
    ∑ j ∈ range (n+1), compositionPrice (Z s i) j * rightPrice b (Z s i) a (n-j)) ?_
  intro a _
  refine mild_sum (S := range (n+1)) (z := fun j s i =>
    compositionPrice (Z s i) j * rightPrice b (Z s i) a (n-j)) ?_
  intro j _
  exact (hs j).mul ((Meet.Trajectory.Mild.const l ‖(b.coord a).toContinuousLinearMap‖).mul
    (growth_derivative h (n-j)).norm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
