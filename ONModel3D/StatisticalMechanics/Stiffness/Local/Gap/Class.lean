module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Contract
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Rate
import Mathlib.Tactic.Linarith

/-! The Poincaré inequality on the cube for functions dominated by a multiple of
the increasing observable `T`. The inequality for each grid would contradict
the two decay rates if it failed in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter MeasureTheory
open scoped Classical Topology unitInterval

variable {V : Type} [Fintype V] {W T : (V → ℝ) → ℝ} {v D S : V → (V → ℝ) → ℝ} {c : V → ℝ}

/-- The integral over the unit cube. -/
def cubeIntegral (f : (V → ℝ) → ℝ) : ℝ := ∫ x : V → I, f fun i => (x i).val

theorem tendsto_grid {f : (V → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (∑ u : V → Fin (n + 2), f (point n u)) / size V n) atTop
      (𝓝 (cubeIntegral f)) :=
  tendsto_gridMean (hf.comp (continuous_pi fun i =>
    continuous_subtypeVal.comp (continuous_apply i)))

theorem cubeIntegral_pos {f : (V → ℝ) → ℝ} (hf : Continuous f) (h : ∀ t, 0 < f t) :
    0 < cubeIntegral f := by
  have hc : Continuous fun x : V → I => f fun i => (x i).val :=
    hf.comp (continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i))
  refine (integral_pos_iff_support_of_nonneg (fun x => (h _).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [show Function.support (fun x : V → I => f fun i => (x i).val) = Set.univ from
    Set.eq_univ_of_forall fun x => (h _).ne', measure_univ]
  exact one_pos

/-- The hypotheses on a test function: its increments are dominated by those of
`T`, and `G i` bounds the squares of its difference quotients. -/
structure Tame (T : (V → ℝ) → ℝ) (F : (V → ℝ) → ℝ) (G : V → (V → ℝ) → ℝ) (K : ℝ) : Prop where
  cont : Continuous F
  contG : ∀ i, Continuous (G i)
  nonneg : 0 ≤ K
  nonnegG : ∀ i t, 0 ≤ G i t
  dominated : ∀ s ∈ Set.Icc (0 : V → ℝ) 1, ∀ t ∈ Set.Icc (0 : V → ℝ) 1, s ≤ t →
    |F t - F s| ≤ K * (T t - T s)
  slope : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : V → Fin (n + 2),
    (n + 1 : ℝ) ^ 2 * (F (point n (up i u)) - F (point n u)) ^ 2 ≤ G i (point n u) + ε

variable {F : (V → ℝ) → ℝ} {G : V → (V → ℝ) → ℝ} {K : ℝ}

/-- The Dirichlet form on fine grids is bounded by a Riemann sum. -/
theorem Tame.form_le (h : Tame T F G K) (hW : Continuous W) (hc : ∀ i, 0 < c i)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      (n + 1 : ℝ) ^ 2 * form (energy W n) c (fun u => F (point n u)) (fun u => F (point n u)) ≤
        ∑ u : V → Fin (n + 2), ∑ i, c i *
          ((Real.exp (W (point n u)) + η) * (G i (point n u) + η)) := by
  obtain ⟨M, hM, hM'⟩ := exists_grid_bound hW
  have hexp := Real.continuous_exp.comp (hW.div_const 2)
  obtain ⟨H, hH, hH'⟩ := exists_grid_bound hexp
  filter_upwards [eventually_all.mpr fun i => h.slope i η hη,
    uniform_step hexp (show 0 < η / (H + 1) by positivity)] with n h1 h2
  rw [form, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hc i).le
  have h3 : flow (energy W n) u (up i u) ≤ Real.exp (W (point n u)) + η := by
    have e1 : flow (energy W n) u (up i u) =
        Real.exp (W (point n u) / 2) * Real.exp (W (point n (up i u)) / 2) := by
      rw [flow, ← Real.exp_add]
      congr 1
      simp only [energy]
      ring
    have e2 : Real.exp (W (point n u)) =
        Real.exp (W (point n u) / 2) * Real.exp (W (point n u) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := (abs_le.mp (h2 u i)).2
    have h5 := (abs_le.mp (hH' _ (point_cube n u))).2
    have h6 := Real.exp_pos (W (point n u) / 2)
    have h7 : Real.exp (W (point n u) / 2) * (η / (H + 1)) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      simp only [Function.comp_apply] at h5
      nlinarith
    simp only [Function.comp_apply] at h4
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left h4 h6.le]
  calc (n + 1 : ℝ) ^ 2 * (flow (energy W n) u (up i u) *
        ((F (point n (up i u)) - F (point n u)) * (F (point n (up i u)) - F (point n u)))) =
      flow (energy W n) u (up i u) *
        ((n + 1 : ℝ) ^ 2 * (F (point n (up i u)) - F (point n u)) ^ 2) := by ring
    _ ≤ (Real.exp (W (point n u)) + η) * (G i (point n u) + η) :=
      mul_le_mul h3 (h1 i u) (by positivity) (by positivity)

theorem center_pair (W F : (V → ℝ) → ℝ) (n : ℕ) :
    pair (weight W n) (fun u => F (point n u) - center W F n) 1 = 0 := by
  have hZ := weight_total_pos W n
  have h1 : pair (weight W n) (fun u => F (point n u) - center W F n) 1 =
      pair (weight W n) (fun u => F (point n u)) 1 - center W F n * pair (weight W n) 1 1 := by
    simp only [pair, Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h1, center, div_mul_cancel₀ _ hZ.ne', sub_self]

theorem center_sq (W F : (V → ℝ) → ℝ) (n : ℕ) :
    pair (weight W n) (fun u => F (point n u) - center W F n)
      (fun u => F (point n u) - center W F n) =
    pair (weight W n) (fun u => F (point n u)) (fun u => F (point n u)) -
      pair (weight W n) (fun u => F (point n u)) 1 ^ 2 / pair (weight W n) 1 1 := by
  have hZ := (weight_total_pos W n).ne'
  have h1 : pair (weight W n) (fun u => F (point n u) - center W F n)
      (fun u => F (point n u) - center W F n) =
      pair (weight W n) (fun u => F (point n u)) (fun u => F (point n u)) -
        2 * center W F n * pair (weight W n) (fun u => F (point n u)) 1 +
          center W F n ^ 2 * pair (weight W n) 1 1 := by
    simp only [pair, Pi.one_apply, mul_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h1, center]
  field_simp
  ring

/-- The variance on the grid converges to the variance on the cube. -/
theorem tendsto_variance (hW : Continuous W) (hF : Continuous F) :
    Tendsto (fun n => pair (weight W n) (fun u => F (point n u) - center W F n)
      (fun u => F (point n u) - center W F n) / size V n) atTop
      (𝓝 (cubeIntegral (fun t => Real.exp (W t) * F t ^ 2) -
        cubeIntegral (fun t => Real.exp (W t) * F t) ^ 2 /
          cubeIntegral fun t => Real.exp (W t))) := by
  have hexp := Real.continuous_exp.comp hW
  have h1 := tendsto_grid (f := fun t => Real.exp (W t) * F t ^ 2) (hexp.mul (hF.pow 2))
  have h2 := tendsto_grid (f := fun t => Real.exp (W t) * F t) (hexp.mul hF)
  have h3 := tendsto_grid (f := fun t => Real.exp (W t)) hexp
  have hZ : 0 < cubeIntegral fun t => Real.exp (W t) :=
    cubeIntegral_pos hexp fun _ => Real.exp_pos _
  refine (h1.sub ((h2.pow 2).div h3 hZ.ne')).congr fun n => ?_
  have hs := (size_pos V n).ne'
  have hz := (weight_total_pos W n).ne'
  rw [center_sq]
  simp only [pair, weight, energy, Pi.one_apply, mul_one, ← sq, one_pow, Pi.div_apply] at hz ⊢
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
