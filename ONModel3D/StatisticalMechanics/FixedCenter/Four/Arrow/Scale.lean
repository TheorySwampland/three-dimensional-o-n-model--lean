module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Law

/-! A perturbation of the log strengths acts by exponential tilting with
the total counts, including both directions on each bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

omit [Fintype E] in
theorem scale_nonneg (hJ : ∀ e, 0 ≤ J e) (r : E → ℝ) (x : ℝ) (e : E) :
    0 ≤ scale J r x e := mul_nonneg (hJ e) (Real.exp_pos _).le

omit [Fintype E] in
theorem scale_zero (J r : E → ℝ) : scale J r 0 = J := by
  ext e
  simp [scale]

omit [Fintype E] in
theorem scale_add (J r : E → ℝ) (x y : ℝ) :
    scale J r (x+y) = scale (scale J r x) r y := by
  ext e
  rw [scale, add_mul, Real.exp_add, scale, scale, mul_assoc]

theorem load_eq (r : E → ℝ) (m : Flow E) :
    load r m = ∑ a, (m a : ℝ) * r a.1 := XY.Current.exponent_eq r m

omit [Fintype V] [DecidableEq V] in
theorem atom_scale (u v : E → V) (J t r : E → ℝ) (x : ℝ) (m : Flow E) :
    atom u v (scale J r x) t m = atom u v J t m * Real.exp (x * load r m) := by
  classical
  simp only [atom, XY.Current.sector, ite_mul, zero_mul]
  split
  · rw [XY.Current.weight, XY.Current.weight, load_eq, mul_sum, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    have hr : Five.Angular.rate (scale J r x) t a =
        Five.Angular.rate J t a * Real.exp (x * r a.1) := by
      unfold Five.Angular.rate scale
      ring
    rw [hr, mul_pow, ← Real.exp_natCast_mul, mul_left_comm x (m a : ℝ), div_mul_eq_mul_div]
  · rfl

theorem hasSum_exp_load (u v : E → V) (J t r : E → ℝ) (x : ℝ) :
    HasSum (fun m => law u v J t m * Real.exp (x * load r m))
      (Z u v (scale J r x) t 1 / Z u v J t 1) := by
  refine ((hasSum_atom u v (scale J r x) t).div_const (Z u v J t 1)).congr_fun fun m => ?_
  rw [law_eq, atom_scale, div_mul_eq_mul_div]

theorem moment_exp_load (u v : E → V) (J t r : E → ℝ) (x : ℝ) :
    moment u v J t (fun m => Real.exp (x * load r m)) :=
  (hasSum_exp_load u v J t r x).summable

theorem avg_exp_load (u v : E → V) (J t r : E → ℝ) (x : ℝ) :
    avg u v J t (fun m => Real.exp (x * load r m)) =
      Z u v (scale J r x) t 1 / Z u v J t 1 :=
  (hasSum_exp_load u v J t r x).tsum_eq

theorem load_single [DecidableEq E] (e : E) (m : Flow E) :
    load (Pi.single e 1) m = total m e := by
  rw [load, sum_eq_single_of_mem e (mem_univ _), Pi.single_eq_same, mul_one]
  exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]

theorem moment_exp_total (u v : E → V) (_hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (e : E) (w : ℝ) :
    moment u v J t (fun m => Real.exp (w * total m e)) := by
  classical
  simpa only [load_single] using moment_exp_load u v J t (Pi.single e 1) w

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
