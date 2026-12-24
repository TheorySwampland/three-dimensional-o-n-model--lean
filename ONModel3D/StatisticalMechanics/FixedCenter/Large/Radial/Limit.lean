module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Variance

/-! The limit of large lengths. The old spins gain one half of the squared force
on every new site in the exponent, and the variance bound passes to these
squares by the Cauchy–Schwarz inequality,
uniform-phase-diagram/arm/radial.md, lines 16–24 and 151–157. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram Filter
open Projection
open scoped InnerProductSpace Topology

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] {N : ℕ+}

/-- The factor one or half of the squared length. -/
def pick : Bool → C(ℝ, ℝ)
  | true => ⟨half, (continuous_id.pow 2).div_const 2⟩
  | false => 1

/-- The limit of the integral over one new site. -/
def cap (N : ℕ+) (b : Bool) (v : SpinSpace N) : ℝ := (area N)⁻¹ * (Real.exp (‖v‖ ^ 2 / 2) *
  if b then mass₁ N + ‖v‖ ^ 2 / 2 * mass₀ N else mass₀ N)

theorem continuous_cap (b : Bool) : Continuous (cap N b) := by
  unfold cap
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem reach_pick (b : Bool) (v : SpinSpace N) :
    Tendsto (fun R => reach (pick b) R v) atTop (𝓝 (cap N b v)) ∧
      ∀ R, 0 ≤ R → 0 ≤ reach (pick b) R v ∧ reach (pick b) R v ≤ cap N b v := by
  cases b with
  | true => exact reach_half v
  | false => exact reach_one v

namespace Frame

variable (M : Frame I E P)

/-- The exponent of the old spins after the integration. -/
def grown (a : Fin N) (s : I → Spin N) : ℝ :=
  ev (M.base a) s + ∑ p, ‖M.pole a p s‖ ^ 2 / 2

omit [Fintype P] [Fintype I] [Fintype E] in
theorem continuous_square (a : Fin N) (p : P) :
    Continuous fun s : I → Spin N => ‖M.pole a p s‖ ^ 2 / 2 :=
  ((M.continuous_pole a p).norm.pow 2).div_const 2

theorem continuous_grown (a : Fin N) : Continuous (M.grown a) :=
  (continuous_ev _).add (continuous_finsetSum _ fun p _ => M.continuous_square a p)

/-- The common factor of all limits. -/
def scale (P : Type) [Fintype P] (N : ℕ+) : ℝ := ((area N)⁻¹ * mass₀ N) ^ Fintype.card P

omit [Fintype I] in
theorem scale_pos : 0 < scale P N := pow_pos (mul_pos (inv_pos.mpr area_pos) mass₀_pos) _

theorem tendsto_gauss (a : Fin N) (T : Poly I N) (b : P → Bool) (F : C(P → ℝ, ℝ))
    (hF : ∀ t, F t = ∏ p, pick (b p) (t p)) :
    Tendsto (fun R => gauss (N - 1) R (F * M.moment a (old T))) atTop
      (𝓝 (∫ s, ev T s * Real.exp (ev (M.base a) s) * ∏ p, cap N (b p) (M.pole a p s) ∂prior I N)) := by
  have h1 : Tendsto (fun R => ∫ s, ev T s * Real.exp (ev (M.base a) s) *
      ∏ p, reach (pick (b p)) R (M.pole a p s) ∂prior I N) atTop
      (𝓝 (∫ s, ev T s * Real.exp (ev (M.base a) s) * ∏ p, cap N (b p) (M.pole a p s) ∂prior I N)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => |ev T s| * Real.exp (ev (M.base a) s) * ∏ p, cap N (b p) (M.pole a p s)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun R => (((continuous_ev T).mul (continuous_ev _).rexp).mul
        (continuous_finsetProd _ fun p _ => (continuous_reach (pick (b p)).continuous R).comp
          (M.continuous_pole a p))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with R hR
      refine ae_of_all _ fun s => ?_
      have h2 (p : P) := (reach_pick (b p) (M.pole a p s)).2 R hR
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Finset.prod_nonneg fun p _ => (h2 p).1)]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ => (h2 p).1) fun p _ => (h2 p).2)
        (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · exact (((continuous_ev T).abs.mul (continuous_ev _).rexp).mul (continuous_finsetProd _
        fun p _ => (continuous_cap (b p)).comp (M.continuous_pole a p))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    · exact ae_of_all _ fun s => (tendsto_finsetProd _ fun p _ =>
        (reach_pick (b p) (M.pole a p s)).1).const_mul _
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact (M.gauss_old hR a T (fun p => pick (b p)) F hF).symm

omit [Fintype I] [Fintype E] in
theorem prod_cap (a : Fin N) (s : I → Spin N) :
    ∏ p, cap N false (M.pole a p s) = scale P N * Real.exp (∑ p, ‖M.pole a p s‖ ^ 2 / 2) := by
  simp only [cap, Bool.false_eq_true, ite_false]
  rw [Real.exp_sum, scale, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by ring

theorem tendsto_zeroth (a : Fin N) (T : Poly I N) :
    Tendsto (fun R => gauss (N - 1) R (M.moment a (old T))) atTop
      (𝓝 (scale P N * ∫ s, ev T s * Real.exp (M.grown a s) ∂prior I N)) := by
  have h := M.tendsto_gauss a T (fun _ => false) 1 fun t => by simp [pick]
  simp only [one_mul] at h
  refine h.mono_right (le_of_eq (congrArg 𝓝 ?_))
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [prod_cap, grown, Real.exp_add]
  ring

theorem tendsto_first [DecidableEq P] (a : Fin N) (T : Poly I N) (p : P) :
    Tendsto (fun R => gauss (N - 1) R (val (X p) * M.moment a (old T))) atTop
      (𝓝 (scale P N * ∫ s, ev T s * (mass₁ N / mass₀ N + ‖M.pole a p s‖ ^ 2 / 2) *
        Real.exp (M.grown a s) ∂prior I N)) := by
  have h := M.tendsto_gauss a T (fun q => decide (q = p)) (val (X p)) fun t => by
    rw [val_apply, eval_X, Finset.prod_eq_single p]
    · simp [pick]
      rfl
    · intro q _ hq
      simp [pick, hq]
    · exact fun h => (h (Finset.mem_univ p)).elim
  refine h.mono_right (le_of_eq (congrArg 𝓝 ?_))
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have h1 : ∏ q, cap N (decide (q = p)) (M.pole a q s) =
      (mass₁ N / mass₀ N + ‖M.pole a p s‖ ^ 2 / 2) * ∏ q, cap N false (M.pole a q s) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase _ (fun q => cap N false (M.pole a q s)) (Finset.mem_univ p), ← mul_assoc]
    congr 1
    · have := (mass₀_pos (N := N)).ne'
      simp only [cap, decide_true, ite_true, Bool.false_eq_true, ite_false]
      field_simp
    · exact Finset.prod_congr rfl fun q hq => by rw [decide_eq_false (Finset.ne_of_mem_erase hq)]
  rw [h1, prod_cap, grown, Real.exp_add]
  ring

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
