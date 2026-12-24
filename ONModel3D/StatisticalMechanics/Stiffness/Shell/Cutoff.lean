module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A lattice cutoff at the scale l with first differences of the order of the
inverse of l and second differences of the order of the inverse square. It is one
between the radii l / 2 and 3 l and vanishes outside the radii l / 4 and 4 l. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open scoped ContDiff

/-- The differences of an array at the scale l. -/
structure Mild (l : ℕ) (K : ℝ) (φ : Site → ℝ) : Prop where
  bound : ∀ x, |φ x| ≤ K
  first : ∀ x (k : Fin 3), |φ (x + Pi.single k 1) - φ x| ≤ K / l
  second : ∀ x (k j : Fin 3), |φ (x + Pi.single k 1 + Pi.single j 1) - φ (x + Pi.single k 1) -
    φ (x + Pi.single j 1) + φ x| ≤ K / (l:ℝ) ^ 2

variable {l : ℕ} {K K' : ℝ} {φ ψ : Site → ℝ}

theorem Mild.nonneg (h : Mild l K φ) : 0 ≤ K := (abs_nonneg _).trans (h.bound 0)

theorem Mild.mul (h : Mild l K φ) (h' : Mild l K' ψ) : Mild l (4 * K * K') fun x => φ x * ψ x := by
  have hK := h.nonneg
  have hK' := h'.nonneg
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hp : 0 ≤ K * K' := mul_nonneg hK hK'
  have key {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨fun x => ?_, fun x k => ?_, fun x k j => ?_⟩
  · exact (key (h.bound x) (h'.bound x)).trans (by linarith)
  · have e : φ (x + Pi.single k 1) * ψ (x + Pi.single k 1) - φ x * ψ x =
        (φ (x + Pi.single k 1) - φ x) * ψ (x + Pi.single k 1) +
          φ x * (ψ (x + Pi.single k 1) - ψ x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (key (h.first x k) (h'.bound _))
      (key (h.bound x) (h'.first x k))).trans ?_)
    have e2 : K / l * K' + K * (K' / l) = 2 * (K * K' / l) := by ring
    have e3 : 4 * K * K' / l = 4 * (K * K' / l) := by ring
    rw [e2, e3]
    linarith [div_nonneg hp hl]
  · let a := φ (x + Pi.single k 1 + Pi.single j 1)
    let b := φ (x + Pi.single k 1)
    let c := φ (x + Pi.single j 1)
    let d := φ x
    let a' := ψ (x + Pi.single k 1 + Pi.single j 1)
    let b' := ψ (x + Pi.single k 1)
    let c' := ψ (x + Pi.single j 1)
    let d' := ψ x
    have e : a * a' - b * b' - c * c' + d * d' = (a - b - c + d) * a' + (b - d) * (a' - b') +
        (c - d) * (a' - c') + d * (a' - b' - c' + d') := by ring
    have h1 : |a' - c'| ≤ K' / l := by
      have := h'.first (x + Pi.single j 1) k
      rwa [add_right_comm] at this
    change |a * a' - b * b' - c * c' + d * d'| ≤ _
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (key (h.second x k j) (h'.bound _))
        (key (h.first x k) (h'.first _ j)))) (key (h.first x j) h1)))
          (key (h.bound x) (h'.second x k j))).trans (le_of_eq ?_))
    ring

theorem Mild.one_sub (h : Mild l K φ) : Mild l (K + 1) fun x => 1 - φ x := by
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  refine ⟨fun x => ?_, fun x k => ?_, fun x k j => ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith [h.bound x]
  · have e : 1 - φ (x + Pi.single k 1) - (1 - φ x) = -(φ (x + Pi.single k 1) - φ x) := by ring
    rw [e, abs_neg]
    exact (h.first x k).trans (div_le_div_of_nonneg_right (by linarith) hl)
  · have e : 1 - φ (x + Pi.single k 1 + Pi.single j 1) - (1 - φ (x + Pi.single k 1)) -
        (1 - φ (x + Pi.single j 1)) + (1 - φ x) = -(φ (x + Pi.single k 1 + Pi.single j 1) -
          φ (x + Pi.single k 1) - φ (x + Pi.single j 1) + φ x) := by ring
    rw [e, abs_neg]
    exact (h.second x k j).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

/-- The first two derivatives of the smooth step are bounded. -/
theorem exists_step_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K ∧
    |deriv (deriv Real.smoothTransition) t| ≤ K := by
  let S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hS1 : ContDiff ℝ ∞ (deriv S) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hS).2
  have hS2 : ContDiff ℝ ∞ (deriv (deriv S)) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hS1).2
  have hz (x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) 1) : deriv S =ᶠ[nhds x] fun _ => 0 := by
    rcases lt_or_ge x 0 with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0:ℝ)) ?_).trans (deriv_const y 0)
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    · have h' : 1 < x := by
        by_contra hn
        exact hx ⟨h, not_lt.mp hn⟩
      filter_upwards [Ioi_mem_nhds h'] with y hy
      refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (1:ℝ)) ?_).trans (deriv_const y 1)
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
  obtain ⟨C₁, h1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hS1.continuous.continuousOn
  obtain ⟨C₂, h2⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hS2.continuous.continuousOn
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun t => ?_⟩
  have h0 : (0:ℝ) ≤ max 1 (max C₁ C₂) := zero_le_one.trans (le_max_left _ _)
  by_cases ht : t ∈ Set.Icc (0:ℝ) 1
  · exact ⟨(h1 t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h2 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have h3 := hz t ht
    have h4 : deriv (deriv S) t = 0 := h3.deriv_eq.trans (deriv_const t 0)
    change |deriv S t| ≤ _ ∧ |deriv (deriv S) t| ≤ _
    rw [h3.self_of_nhds, h4, abs_zero]
    exact ⟨h0, h0⟩

/-- A step in one coordinate. -/
def ramp (l : ℕ) (c a : ℝ) (i : Fin 3) (x : Site) : ℝ := Real.smoothTransition (c + a * x i / l)

theorem ramp_mem (l : ℕ) (c a : ℝ) (i : Fin 3) (x : Site) : ramp l c a i x ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_ramp : ∃ K : ℝ, ∀ (l : ℕ) (c a : ℝ) (i : Fin 3), |a| ≤ 4 → Mild l K (ramp l c a i) := by
  obtain ⟨K, hK, h⟩ := exists_step_bound
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hd : Differentiable ℝ S := hS.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv S) :=
    ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hS).2.differentiable (by simp)
  have m1 (s t : ℝ) : |S (s + t) - S s| ≤ K * |t| := by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := S) (C := K)
      (fun x _ => hd x) (fun x _ => (h x).1) (Set.mem_univ s) (Set.mem_univ (s + t))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using this
  have m2 (s t : ℝ) : |deriv S (s + t) - deriv S s| ≤ K * |t| := by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv S) (C := K)
      (fun x _ => hd1 x) (fun x _ => (h x).2) (Set.mem_univ s) (Set.mem_univ (s + t))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using this
  have m3 (s t r : ℝ) : |S (s + t + r) - S (s + t) - S (s + r) + S s| ≤ K * |t| * |r| := by
    have hg (x : ℝ) : HasDerivAt (fun x => S (x + t) - S x) (deriv S (x + t) - deriv S x) x :=
      ((hd _).hasDerivAt.comp_add_const x t).sub (hd x).hasDerivAt
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun x => S (x + t) - S x)
      (C := K * |t|) (fun x _ => (hg x).differentiableAt) (fun x _ => by
        rw [(hg x).deriv]
        exact m2 x t) (Set.mem_univ s) (Set.mem_univ (s + r))
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at this
    refine le_trans (le_of_eq (congrArg abs ?_)) this
    rw [add_right_comm s r t]
    ring
  refine ⟨16 * K, fun l c a i ha => ?_⟩
  let δ (k : Fin 3) : ℝ := if i = k then a / l else 0
  have hδ (k : Fin 3) : |δ k| ≤ 4 / l := by
    simp only [δ]
    split_ifs
    · rw [abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg l)
    · rw [abs_zero]
      positivity
  have hs (x : Site) (k : Fin 3) :
      ramp l c a i (x + Pi.single k 1) = S (c + a * x i / l + δ k) := by
    rw [ramp]
    congr 1
    by_cases hk : i = k
    · subst hk
      simp only [δ, Pi.add_apply, Pi.single_eq_same, ite_true, Int.cast_add, Int.cast_one]
      ring
    · simp [δ, hk]
  refine ⟨fun x => ?_, fun x k => ?_, fun x k j => ?_⟩
  · have h1 := ramp_mem l c a i x
    rw [abs_of_nonneg h1.1]
    linarith [h1.2]
  · rw [hs]
    refine (m1 _ _).trans ((mul_le_mul_of_nonneg_left (hδ k) hK0).trans ?_)
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg l)
  · have h1 : ramp l c a i (x + Pi.single k 1 + Pi.single j 1) =
        S (c + a * x i / l + δ k + δ j) := by
      rw [hs]
      congr 2
      by_cases hk : i = k
      · subst hk
        simp only [δ, Pi.add_apply, Pi.single_eq_same, ite_true, Int.cast_add, Int.cast_one]
        ring
      · simp [δ, hk]
    rw [h1, hs, hs]
    refine (m3 _ _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hδ k) hK0) (hδ j)
      (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
