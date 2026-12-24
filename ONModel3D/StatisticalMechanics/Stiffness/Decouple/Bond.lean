module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Blur
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Summation by parts over the sites of a box. The conditional covariances with
the oriented products are odd in the bond, so the sum against a test function
contains only its differences and the distances of the reading to its means over
single spins, continuity/scalar-variance/physical.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open Walk (speed)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {x y : Site}
  {H Ψ : SpinConfiguration N → ℝ} {D V : Site → SpinConfiguration N → ℝ} {g : Site → ℝ}
  {A B G : ℝ} {n m : ℕ}

/-- The unit step in a coordinate direction. -/
def stride (i : Fin 3) : Site := Pi.single i 1

theorem stride_apply (i j : Fin 3) : stride i j = 0 ∨ stride i j = 1 := by
  by_cases h : j = i
  · subst h
    exact .inr (Pi.single_eq_same _ _)
  · exact .inl (Pi.single_eq_of_ne h _)

theorem sub_mem_box (hnm : n + 1 ≤ m) (hx : x ∈ box n) (i : Fin 3) : x - stride i ∈ box m := by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hx ⊢
  intro j
  have h1 := hx j
  have h2 := stride_apply i j
  simp only [Pi.sub_apply]
  omega

theorem box_subset (hnm : n ≤ m) : box n ⊆ box m := fun x hx => by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hx ⊢
  intro j
  have h1 := hx j
  omega

theorem add_mem_box (hnm : n + 1 ≤ m) (hx : x ∈ box n) (i : Fin 3) : x + stride i ∈ box m := by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hx ⊢
  intro j
  have h1 := hx j
  have h2 := stride_apply i j
  simp only [Pi.add_apply]
  omega

/-- A sum over ordered neighbours as a sum over bonds. -/
theorem sum_neighbor (hnm : n + 1 ≤ m) {T : Site → Site → ℝ} (h0 : ∀ x ∉ box n, ∀ y, T x y = 0) :
    ∑ x ∈ box n, ∑ y ∈ adjacent x, T x y =
      ∑ i : Fin 3, ∑ x ∈ box m, (T x (x + stride i) + T (x + stride i) x) := by
  have hs : box n ⊆ box m := box_subset (by omega)
  simp only [sum_adjacent, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := box n)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_subset hs fun x _ hx => h0 x hx _
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hj : Function.Injective fun x : Site => x - stride i := sub_left_injective
    have h1 : ∑ x ∈ box n, T x (x - Pi.single i 1) =
        ∑ y ∈ (box n).image fun x => x - stride i, T (y + stride i) y := by
      rw [Finset.sum_image fun x _ y _ h => hj h]
      simp only [sub_add_cancel]
      rfl
    rw [h1]
    refine Finset.sum_subset (fun y hy => ?_) fun y _ hy => h0 _ (fun h => hy ?_) _
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact sub_mem_box hnm hx i
    · exact Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right _ _⟩

theorem twirl_swap (E : Axes N) (x y : Site) (σ : SpinConfiguration N) :
    twirl E y x σ = -twirl E x y σ := by
  rw [twirl, twirl]
  ring

theorem shared_swap (β : ℝ) (E : Axes N) (H : SpinConfiguration N → ℝ) (x y : Site)
    (σ : SpinConfiguration N) :
    shared β E H (twirl E y x) σ = -shared β E H (twirl E x y) σ := by
  simp only [shared, quench, twirl_swap E x y, mul_neg, integral_neg]
  ring

theorem measurable_shared (hβ : 0 ≤ β) (hH : Continuous H) (x y : Site) :
    Measurable (shared β E H (twirl E x y)) :=
  (measurable_quench hβ 0 E (hH.mul (continuous_twirl E x y))).sub
    ((measurable_quench hβ 0 E hH).mul (measurable_quench hβ 0 E (continuous_twirl E x y)))

theorem abs_shared_le (hA : ∀ σ, |H σ| ≤ A) (x y : Site) (σ : SpinConfiguration N) :
    |shared β E H (twirl E x y) σ| ≤ 4 * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA σ)
  have h1 : |quench β 0 E (fun τ => H τ * twirl E x y τ) σ| ≤ A * 2 :=
    abs_quench_le β 0 E (fun τ => by
      rw [abs_mul]
      exact mul_le_mul (hA τ) (abs_twirl_le E x y τ) (abs_nonneg _) hA0) σ
  have h2 : |quench β 0 E H σ * quench β 0 E (twirl E x y) σ| ≤ A * 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_quench_le β 0 E hA σ) (abs_quench_le β 0 E (abs_twirl_le E x y) σ)
      (abs_nonneg _) hA0
  exact (abs_sub _ _).trans (by linarith)

theorem abs_integral_scale_le {F K : SpinConfiguration N → ℝ} {c : ℝ} (hc : |c| ≤ G) :
    |c * ∫ σ, F σ * K σ ∂ν.toMeasure| ≤ G * ∫ σ, |F σ * K σ| ∂ν.toMeasure := by
  rw [abs_mul]
  exact mul_le_mul hc abs_integral_le_integral_abs (abs_nonneg _) ((abs_nonneg _).trans hc)

/-- One bond of the sum. -/
theorem bond_eq (hβ : 0 ≤ β) (hH : Continuous H) (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B)
    (g : Site → ℝ) (x y : Site) :
    g x * ∫ σ, shared β E H (twirl E x y) σ * blur x Ψ σ ∂ν.toMeasure +
      g y * ∫ σ, shared β E H (twirl E y x) σ * blur y Ψ σ ∂ν.toMeasure =
        ∫ σ, shared β E H (twirl E x y) σ * ((g x - g y) * Ψ σ) ∂ν.toMeasure +
          -g x * ∫ σ, shared β E H (twirl E x y) σ * (Ψ σ - blur x Ψ σ) ∂ν.toMeasure +
            g y * ∫ σ, shared β E H (twirl E x y) σ * (Ψ σ - blur y Ψ σ) ∂ν.toMeasure := by
  obtain ⟨A, hA⟩ := exists_bound hH
  let c := shared β E H (twirl E x y)
  have hi {K : SpinConfiguration N → ℝ} {C : ℝ} (hK : Measurable K) (hC : ∀ σ, |K σ| ≤ C) :
      Integrable (fun σ => c σ * K σ) ν.toMeasure := by
    refine Integrable.of_bound ((measurable_shared hβ hH x y).mul hK).aestronglyMeasurable
      (4 * A * C) (.of_forall fun σ => ?_)
    change |c σ * K σ| ≤ _
    rw [abs_mul]
    exact mul_le_mul (abs_shared_le hA x y σ) (hC σ) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_shared_le (β := β) (E := E) hA x y σ))
  have i0 := hi hΨ hB
  have i1 (z : Site) := hi (measurable_blur hΨ z) (abs_blur_le hB z)
  have e1 : ∫ σ, c σ * ((g x - g y) * Ψ σ) ∂ν.toMeasure =
      (g x - g y) * ∫ σ, c σ * Ψ σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  have e2 (z : Site) : ∫ σ, c σ * (Ψ σ - blur z Ψ σ) ∂ν.toMeasure =
      ∫ σ, c σ * Ψ σ ∂ν.toMeasure - ∫ σ, c σ * blur z Ψ σ ∂ν.toMeasure := by
    rw [← integral_sub i0 (i1 z)]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  have e3 : ∫ σ, shared β E H (twirl E y x) σ * blur y Ψ σ ∂ν.toMeasure =
      -∫ σ, c σ * blur y Ψ σ ∂ν.toMeasure := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun σ => by simp only [shared_swap β E H x y, c]; ring)
  change g x * ∫ σ, c σ * blur x Ψ σ ∂ν.toMeasure + _ = ∫ σ, c σ * ((g x - g y) * Ψ σ) ∂ν.toMeasure +
    -g x * ∫ σ, c σ * (Ψ σ - blur x Ψ σ) ∂ν.toMeasure +
      g y * ∫ σ, c σ * (Ψ σ - blur y Ψ σ) ∂ν.toMeasure
  rw [e1, e2, e2, e3]
  ring

/-- The difference of the two pairings in one box. -/
theorem abs_sum_difference_le (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hH : HasRotation E H V) (hD : HasGradient E ν (quench β 0 E H) D)
    (hΨ : Measurable Ψ) (hB : ∀ σ, |Ψ σ| ≤ B) (hc : ∀ σ, Ψ (cover E σ) = Ψ σ)
    (hW : ∀ x ∈ box n, Integrable (fun σ => speed β E x σ * D x (cover E σ)) ν.toMeasure)
    (hg : ∀ x ∉ box n, g x = 0) (hG : ∀ x, |g x| ≤ G) (hnm : n + 1 ≤ m) :
    |∑ x ∈ box n, g x * (∫ σ, speed β E x σ * D x (cover E σ) * Ψ σ ∂ν.toMeasure -
        ∫ σ, V x σ * Ψ σ ∂ν.toMeasure)| ≤
      G * ∑ x ∈ box n, ∫ σ, |speed β E x σ * D x (cover E σ) * (Ψ σ - blur x Ψ σ)| ∂ν.toMeasure +
        G * ∑ x ∈ box n, ∫ σ, |V x σ * (Ψ σ - blur x Ψ σ)| ∂ν.toMeasure +
          β * ∑ i : Fin 3, (∑ x ∈ box m, ∫ σ, |shared β E H (twirl E x (x + stride i)) σ *
              ((g x - g (x + stride i)) * Ψ σ)| ∂ν.toMeasure +
            G * ∑ x ∈ box m, ∫ σ, |shared β E H (twirl E x (x + stride i)) σ *
              (Ψ σ - blur x Ψ σ)| ∂ν.toMeasure +
            G * ∑ x ∈ box m, ∫ σ, |shared β E H (twirl E x (x + stride i)) σ *
              (Ψ σ - blur (x + stride i) Ψ σ)| ∂ν.toMeasure) := by
  let W (x : Site) (σ : SpinConfiguration N) := speed β E x σ * D x (cover E σ)
  let T (x y : Site) := g x * ∫ σ, shared β E H (twirl E x y) σ * blur x Ψ σ ∂ν.toMeasure
  have hsplit {F : SpinConfiguration N → ℝ} (hF : Integrable F ν.toMeasure) (x : Site) :
      ∫ σ, F σ * Ψ σ ∂ν.toMeasure = ∫ σ, F σ * (Ψ σ - blur x Ψ σ) ∂ν.toMeasure +
        ∫ σ, F σ * blur x Ψ σ ∂ν.toMeasure := by
    have i1 : Integrable (fun σ => F σ * Ψ σ) ν.toMeasure :=
      hF.mul_bdd hΨ.aestronglyMeasurable (.of_forall hB)
    have i2 : Integrable (fun σ => F σ * blur x Ψ σ) ν.toMeasure :=
      hF.mul_bdd (measurable_blur hΨ x).aestronglyMeasurable (.of_forall (abs_blur_le hB x))
    have e : (fun σ => F σ * (Ψ σ - blur x Ψ σ)) = fun σ => F σ * Ψ σ - F σ * blur x Ψ σ :=
      funext fun σ => mul_sub _ _ _
    rw [e, integral_sub i1 i2, sub_add_cancel]
  have h1 : ∑ x ∈ box n, g x * (∫ σ, W x σ * Ψ σ ∂ν.toMeasure - ∫ σ, V x σ * Ψ σ ∂ν.toMeasure) =
      ∑ x ∈ box n, g x * ∫ σ, W x σ * (Ψ σ - blur x Ψ σ) ∂ν.toMeasure +
        ∑ x ∈ box n, -g x * ∫ σ, V x σ * (Ψ σ - blur x Ψ σ) ∂ν.toMeasure +
          β * ∑ x ∈ box n, ∑ y ∈ adjacent x, T x y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h2 := integral_difference hβ hν ha hH hD (isBlind_blur hΨ hB hc x)
    rw [hsplit (hW x hx) x, hsplit (integrable_spin (hH.continuous_deriv x)) x, ← Finset.mul_sum]
    linear_combination g x * h2
  change |∑ x ∈ box n, g x * (∫ σ, W x σ * Ψ σ ∂ν.toMeasure - ∫ σ, V x σ * Ψ σ ∂ν.toMeasure)| ≤ _
  rw [h1]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      abs_integral_scale_le (hG x))
  · rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      abs_integral_scale_le ((abs_neg _).trans_le (hG x)))
  · rw [abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    rw [sum_neighbor hnm fun x hx y => by simp only [T, hg x hx, zero_mul]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    simp only [T]
    rw [bond_eq hβ.le hH.continuous hΨ hB]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add abs_integral_le_integral_abs
      (abs_integral_scale_le ((abs_neg _).trans_le (hG x)))) (abs_integral_scale_le (hG _)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
