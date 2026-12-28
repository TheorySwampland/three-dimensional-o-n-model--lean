module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Uniform boundedness of the finite coefficients survives differentiation,
formal composition, and substitution into an actual analytic field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet
open scoped Topology ENNReal

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {p : Family ι E F} {q : Family ι F G}

theorem bounded_comp (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) :
    BoundedCoeff l (fun t => (q t).comp (p t)) := by
  intro n
  refine IsBigO.fun_sum (s := univ)
    (A := fun c : Composition n => fun t => (q t).compAlongComposition (p t) c) ?_
  intro c _
  have he : (fun s => ∏ i, ‖p s (c.blocksFun i)‖) =O[l] fun _ => (1 : ℝ) := by
    simpa only [prod_const_one] using IsBigO.finsetProd (s := univ)
      (f := fun i s => ‖p s (c.blocksFun i)‖) (g := fun _ _ => (1 : ℝ))
      (l := l) (fun i _ => (hp _).norm_left)
  refine (IsBigO.of_norm_le fun s => (q s).compAlongComposition_norm (p s) c).trans ?_
  simpa only [one_mul] using (hq c.length).norm_left.mul he

theorem bounded_linear (L : F →L[ℝ] G) (hp : BoundedCoeff l p) :
    BoundedCoeff l (fun t => L.compFormalMultilinearSeries (p t)) := by
  intro n
  refine (IsBigO.of_norm_le fun t => L.norm_compContinuousMultilinearMap_le (p t n)).trans ?_
  exact (hp n).norm_left.const_mul_left _

theorem bounded_change (hp : BoundedCoeff l p) (k : ℕ) :
    BoundedCoeff l (fun t => (p t).changeOriginSeries k) := by
  intro n
  refine IsBigO.fun_sum (s := univ) (A := fun s : {s : Finset (Fin (k+n)) // s.card = n} =>
    fun t => (p t).changeOriginSeriesTerm k n s s.property) ?_
  intro s _
  exact (IsBigO.of_norm_le fun t => ((p t).norm_changeOriginSeriesTerm k n s s.property).le).trans
    (hp (k+n)).norm_left

theorem bounded_deriv (hp : BoundedCoeff l p) :
    BoundedCoeff l (fun t => (p t).derivSeries) :=
  bounded_linear (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    (bounded_change hp 1)

theorem bounded_substitute [CompleteSpace G] {W : F → G}
    {d : FormalMultilinearSeries ℝ F G} {a : F} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall W d a R) (hp : BoundedCoeff l p)
    (ht : Tendsto (fun t => origin (p t)) l (𝓝 a)) :
    BoundedCoeff l (fun t => substitute d a (p t)) :=
  bounded_comp (centered_bounded hp) (moving_expansion h ht).1

theorem origin_comp (p : FormalMultilinearSeries ℝ E F) (q : FormalMultilinearSeries ℝ F G) :
    origin (q.comp p) = origin q := q.comp_coeff_zero' p _

theorem origin_deriv (p : FormalMultilinearSeries ℝ E F) (x : E) :
    origin p.derivSeries x = p 1 (fun _ => x) := by
  let L := continuousMultilinearCurryFin1 ℝ E F (p 1)
  have he : p.partialSum (1+1) = fun v => origin p + L v := by
    funext v
    have h₀ : p 0 (fun _ => v) = origin p := congrArg (p 0) (Subsingleton.elim _ _)
    simp only [FormalMultilinearSeries.partialSum, sum_range_succ, sum_range_zero, zero_add, h₀]
    rfl
  have hd := derivative_partialSum p 1 0
  rw [he, show p.derivSeries.partialSum 1 0 = origin p.derivSeries from
    sum_range_one (fun i => p.derivSeries i (fun _ => 0))] at hd
  rw [hd.unique (L.hasFDerivAt.const_add (origin p))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
