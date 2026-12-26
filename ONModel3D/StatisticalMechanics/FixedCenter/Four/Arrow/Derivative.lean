module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Statistic

/-! Differentiation of an unnormalized arrow statistic along a perturbation
of the log strengths. On a bounded interval the integrable endpoint values
dominate the differentiated terms, for either sign of the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

variable {r : E → ℝ} {f : Flow E → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem atom_norm_mono (u v : E → V) (J t : E → ℝ) {x y : ℝ} (m : Flow E)
    (h : x * load r m ≤ y * load r m) :
    ‖atom u v (scale J r x) t m‖ ≤ ‖atom u v (scale J r y) t m‖ := by
  rw [atom_scale, atom_scale, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (norm_nonneg _)

omit [Fintype V] [DecidableEq V] in
theorem atom_norm_bound (u v : E → V) (J t r : E → ℝ) {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) (m : Flow E) (c : ℝ) :
    ‖atom u v (scale J r x) t m * c‖ ≤
      ‖atom u v (scale J r a) t m * c‖ + ‖atom u v (scale J r b) t m * c‖ := by
  rcases _root_.le_total 0 (load r m) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (atom_norm_mono _ _ _ _ _
      (mul_le_mul_of_nonneg_right hx.2.le h)) (norm_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (atom_norm_mono _ _ _ _ _
      (mul_le_mul_of_nonpos_right hx.1.le h)) (norm_nonneg _)

omit [Fintype V] [DecidableEq V] in
theorem deriv_atom (u v : E → V) (J t r : E → ℝ) (x : ℝ) (m : Flow E) (c : ℝ) :
    HasDerivAt (fun z => atom u v (scale J r z) t m * c)
      (atom u v (scale J r x) t m * (c * load r m)) x := by
  simp_rw [atom_scale]
  refine ((((hasDerivAt_id' x).mul_const (load r m)).exp.const_mul
    (atom u v J t m)).mul_const c).congr_deriv ?_
  ring

theorem deriv_statistic (hJ : ∀ e, 0 ≤ J e) (x : ℝ)
    (hf : ∀ z, moment u v (scale J r z) t f)
    (hg : ∀ z, moment u v (scale J r z) t (fun m => f m * load r m)) :
    HasDerivAt (fun z => avg u v (scale J r z) t f * Z u v (scale J r z) t 1)
      (avg u v (scale J r x) t (fun m => f m * load r m) * Z u v (scale J r x) t 1) x := by
  have hi (z : ℝ) := (hf z).atom_sum (scale_nonneg hJ _ _)
  have hj (z : ℝ) := (hg z).atom_sum (scale_nonneg hJ _ _)
  have hx : x ∈ Set.Ioo (x-1) (x+1) := ⟨by linarith, by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun m z => atom u v (scale J r z) t m * f m)
    (g' := fun m z => atom u v (scale J r z) t m * (f m * load r m))
    (((hj (x-1)).summable.norm).add ((hj (x+1)).summable.norm))
    isOpen_Ioo isPreconnected_Ioo (fun m z _ => deriv_atom u v J t r z m _)
    (fun m _ hz => atom_norm_bound u v J t r hz m _) hx (hi x).summable hx
  exact (h.congr_deriv (hj x).tsum_eq).congr_of_eventuallyEq
    (.of_forall fun z => (hi z).tsum_eq.symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
