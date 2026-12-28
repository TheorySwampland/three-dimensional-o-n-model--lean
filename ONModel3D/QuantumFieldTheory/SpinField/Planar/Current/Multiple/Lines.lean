module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Derivatives from motions of single points

A function of finitely many points is controlled at all orders if each
point can move along each axis over a complex disk, near a fixed
configuration, with a common bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry Metric Function
open scoped ContDiff

variable {σ : Type} [Fintype σ] {δ r B : ℝ}

/-- All mutual distances are at least δ. -/
def Apart (δ : ℝ) (y : σ → Point 2) : Prop := ∀ i j, i ≠ j → δ ≤ radius (y i - y j)

omit [Fintype σ] in
theorem Apart.injective {y : σ → Point 2} (hy : Apart δ y) (hδ : 0 < δ) : Injective y := by
  intro i j he
  by_contra hne
  have h := hy i j hne
  rw [he, sub_self] at h
  simp [radius] at h
  linarith

omit [Fintype σ] in
theorem Apart.mono {y : σ → Point 2} (hy : Apart δ y) {ε : ℝ} (h : ε ≤ δ) : Apart ε y :=
  fun i j hij => h.trans (hy i j hij)

theorem radius_nonneg (v : Point 2) : 0 ≤ radius v := Real.sqrt_nonneg _

theorem radius_le_norm (v : Point 2) : radius v ≤ 2 * ‖v‖ := by
  have hb (i : Fin 3) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  nlinarith [hb 0, hb 1, hb 2, sq_nonneg ‖v‖]

theorem norm_le_radius (v : Point 2) : ‖v‖ ≤ radius v := by
  refine (pi_norm_le_iff_of_nonneg (radius_nonneg v)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem radius_axis (d : Fin 3) : radius (axis d : Point 2) = 1 := by
  fin_cases d <;> simp [radius, axis, Fin.sum_univ_three]

theorem radius_triangle (x y : Point 2) : radius (x + y) ≤ radius x + radius y := by
  have h := Stress.Fixed.Shell.Plane.radius_sub (x + y) y
  rwa [add_sub_cancel_right] at h

theorem radius_line (t : ℝ) {e : Point 2} (he : radius e = 1) : radius (t • e) = |t| := by
  rcases le_total 0 t with h | h
  · rw [radius_smul h, he, mul_one, abs_of_nonneg h]
  · rw [← radius_neg, ← neg_smul, radius_smul (neg_nonneg.mpr h), he, mul_one, abs_of_nonpos h]

omit [Fintype σ] in
/-- Moving every point by at most s costs 2s in the spacing. -/
theorem Apart.near {y v : σ → Point 2} (hy : Apart δ y) {s : ℝ}
    (hv : ∀ i, radius (v i - y i) ≤ s) : Apart (δ - 2 * s) v := by
  intro i j hij
  have h₁ := radius_triangle (v i - v j) (y i - v i)
  have h₂ := radius_triangle (y i - v j) (v j - y j)
  rw [show v i - v j + (y i - v i) = y i - v j by abel, ← radius_neg (y i - v i), neg_sub] at h₁
  rw [show y i - v j + (v j - y j) = y i - y j by abel] at h₂
  linarith [hy i j hij, hv i, hv j]

/-- Each point moves over a complex disk of radius r along each axis. -/
def Lines [DecidableEq σ] (f : (σ → Point 2) → ℝ) (v : σ → Point 2) (r B : ℝ) : Prop :=
  ∀ (i : σ) (d : Fin 3), ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
    (∀ w ∈ ball 0 r, ‖F w‖ ≤ B) ∧
      ∀ t : ℝ, |t| < r → F t = (f (update v i (v i + t • axis d)) : ℂ)

private def flat : ((σ × Fin 3) → ℝ) ≃L[ℝ] (σ → Point 2) :=
  (LinearEquiv.curry ℝ ℝ σ (Fin 3)).toContinuousLinearEquiv

private theorem flat_radius (u : (σ × Fin 3) → ℝ) (i : σ) : radius (flat u i) ≤ 2 * ‖u‖ := by
  refine (radius_le_norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun d => norm_le_pi_norm u (i, d)

private theorem flat_update [DecidableEq σ] (y : σ → Point 2) (u : (σ × Fin 3) → ℝ)
    (i : σ) (d : Fin 3) (t : ℝ) :
    y + flat (update u (i, d) t) =
      update (y + flat u) i ((y + flat u) i + (t - u (i, d)) • axis d) := by
  funext j k
  by_cases hj : j = i
  · subst j
    rw [update_self]
    by_cases hk : k = d
    · subst k
      simp [flat, axis]
    · simp [flat, axis, hk]
  · rw [update_of_ne hj]
    simp [flat, hj]

/-- Common complex lines near y bound every derivative at y. -/
theorem line_derivative (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (σ → Point 2) → ℝ) (y : σ → Point 2) (r B : ℝ), 0 < r → 0 < B →
      (∀ v, (∀ i, radius (v i - y i) ≤ r) → ContDiffAt ℝ ∞ f v ∧ Lines f v r B) →
        ‖iteratedFDeriv ℝ n f y‖ ≤ C * B * (r⁻¹) ^ n := by
  obtain ⟨C, hC, hc⟩ := Chart.derivative (ι := σ × Fin 3) n
  let P := (flat (σ := σ)).symm.toContinuousLinearMap
  refine ⟨C * 4 ^ n * ‖P‖ ^ n, by positivity, fun f y r B hr hB h => ?_⟩
  let s := r / 4
  have hs : 0 < s := by positivity
  let g := fun u : (σ × Fin 3) → ℝ => f (y + flat u)
  have ha (u) (hu : ‖u‖ ≤ s) (i : σ) : radius ((y + flat u : σ → Point 2) i - y i) ≤ r := by
    rw [Pi.add_apply, add_sub_cancel_left]
    refine (flat_radius u i).trans ?_
    simp only [s] at hu
    linarith
  have hf (u) (hu : ‖u‖ ≤ s) : ContDiffAt ℝ ∞ g u :=
    (h _ (ha u hu)).1.comp u (contDiffAt_const.add (flat (σ := σ)).contDiff.contDiffAt)
  have hsec : Chart.Sections g s B := by
    rintro ⟨i, d⟩ u hu
    obtain ⟨F, hF, hb, ht⟩ := (h _ (ha u hu)).2 i d
    have hp : |u (i, d)| ≤ s := (norm_le_pi_norm u (i, d)).trans hu
    have hm : Set.MapsTo (fun w : ℂ => w - (u (i, d) : ℂ)) (ball 0 (2*s)) (ball 0 r) := by
      intro w hw
      rw [mem_ball_zero_iff] at hw ⊢
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [s] at hw hp
      linarith
    refine ⟨fun w => F (w - (u (i, d) : ℂ)), hF.comp (by fun_prop) hm,
      fun w hw => hb _ (hm hw), fun t ht' => ?_⟩
    have hlt : |t - u (i, d)| < r := by
      refine (abs_sub _ _).trans_lt ?_
      simp only [s] at ht' hp
      linarith
    have hg := ht _ hlt
    rw [Complex.ofReal_sub] at hg
    refine hg.trans ?_
    simp only [g, flat_update]
  have hb := hc g s B hs hB
    (fun u hu => (hf u (by simpa using hu)).continuousAt.continuousWithinAt) hsec
  have hw : ‖iteratedFDeriv ℝ n f y‖ = ‖iteratedFDeriv ℝ n (g ∘ P) 0‖ := by
    have he : g ∘ P = fun v => f (y + v) := by
      funext v
      simp [g, P]
    rw [he, iteratedFDeriv_comp_add_left, add_zero]
  have hs' : ContDiffOn ℝ ∞ g (ball 0 s) := fun u hu =>
    (hf u (mem_ball_zero_iff.mp hu).le).contDiffWithinAt
  have h₀ : P 0 ∈ ball (0 : (σ × Fin 3) → ℝ) s := by simpa using hs
  have hp := Chart.norm_comp_right P isOpen_ball hs' h₀ n
  rw [map_zero] at hp
  rw [hw]
  refine hp.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_)
  have hr' : s⁻¹ ^ n = 4 ^ n * (r⁻¹) ^ n := by
    rw [inv_div, div_eq_mul_inv, mul_pow]
  rw [hr']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
