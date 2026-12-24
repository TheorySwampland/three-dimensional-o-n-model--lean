module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Pair
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! The derivative of a conditional expectation of the signs in a quadrant angle.
Turning the spin of the environment at one site changes both amplitudes there.
The expectation changes by the derivative of the function and by its covariance
with the score, continuity/scalar-variance/field.md (7). The formula holds in
infinite volume and in every finite region with positive exterior signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude swirl swirlAt)
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {η : SpinConfiguration N}
  {A : Finset Site} {x y : Site}

/-- The derivative of the energy of both colours in the quadrant angle at `x`. -/
def score (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) (p : Tables) : ℝ :=
  amplitude E.p η x * tension β s v (amplitude E.q η) x p.2 -
    amplitude E.q η x * tension β s v (amplitude E.p η) x p.1

/-- The sites whose signs enter the score. -/
def star (x : Site) : Finset Site := insert x (adjacent x)

theorem reads_score (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : Reads (star x) (score β s E v x η) := by
  intro p q h
  have hx := h x (Finset.mem_insert_self _ _)
  have ht (a : Site → ℝ) (ω ω' : Site → Bool) (h0 : ω x = ω' x)
      (h1 : ∀ y ∈ adjacent x, ω y = ω' y) : tension β s v a x ω = tension β s v a x ω' := by
    unfold tension
    rw [h0, Finset.sum_congr rfl fun y hy => by rw [h1 y hy]]
  unfold score
  rw [ht _ p.1 q.1 hx.1 fun y hy => (h y (Finset.mem_insert_of_mem hy)).1,
    ht _ p.2 q.2 hx.2 fun y hy => (h y (Finset.mem_insert_of_mem hy)).2]

theorem p_swirl (E : Axes N) (θ : ℝ) (w : Spin N) : ⟪E.p, (swirl E θ w).val⟫_ℝ =
    ⟪E.p, w.val⟫_ℝ * Real.cos θ - ⟪E.q, w.val⟫_ℝ * Real.sin θ := E.p_join _ _ _

theorem q_swirl (E : Axes N) (θ : ℝ) (w : Spin N) : ⟪E.q, (swirl E θ w).val⟫_ℝ =
    ⟪E.p, w.val⟫_ℝ * Real.sin θ + ⟪E.q, w.val⟫_ℝ * Real.cos θ := E.q_join _ _ _

theorem amplitude_swirlAt (u : SpinSpace N) (E : Axes N) (x : Site) (θ : ℝ)
    (η : SpinConfiguration N) : amplitude u (swirlAt E x θ η) =
      Function.update (amplitude u η) x |⟪u, (swirl E θ (η x)).val⟫_ℝ| := by
  funext y
  by_cases h : y = x
  · subst h
    simp [amplitude, swirlAt]
  · simp [amplitude, swirlAt, h]

theorem swirlAt_zero (E : Axes N) (x : Site) (η : SpinConfiguration N) : swirlAt E x 0 η = η := by
  have h : swirl E 0 (η x) = η x := E.ext_spin (E.base_join _ _ _)
    (by simp [p_swirl]) (by simp [q_swirl])
  rw [swirlAt, h, Function.update_eq_self]

/-- Expectations after turning one spin of the environment. -/
theorem integral_swirl (hβ : 0 ≤ β) (E : Axes N) (v : Option (Finset Site)) (x : Site) (θ : ℝ)
    (η : SpinConfiguration N) {f : Tables → ℝ} (hf : Reads A f) :
    let Δ (p : Tables) := (|⟪E.p, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.p η x) *
        tension β s v (amplitude E.p η) x p.1 +
      (|⟪E.q, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.q η x) *
        tension β s v (amplitude E.q η) x p.2
    ∫ p, f p ∂pairLaw β s E v (swirlAt E x θ η) =
      (∫ p, f p * Real.exp (Δ p) ∂pairLaw β s E v η) /
        ∫ p, Real.exp (Δ p) ∂pairLaw β s E v η := by
  intro Δ
  let P := single β s v (amplitude E.p η)
  let Q := single β s v (amplitude E.q η)
  let X (ω : Site → Bool) := Real.exp ((|⟪E.p, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.p η x) *
    tension β s v (amplitude E.p η) x ω)
  let Y (ω : Site → Bool) := Real.exp ((|⟪E.q, (swirl E θ (η x)).val⟫_ℝ| - amplitude E.q η x) *
    tension β s v (amplitude E.q η) x ω)
  have cX : Continuous X := (continuous_const.mul (continuous_tension _ _ _ _ _)).rexp
  have cY : Continuous Y := (continuous_const.mul (continuous_tension _ _ _ _ _)).rexp
  have hΔ (p : Tables) : Real.exp (Δ p) = X p.1 * Y p.2 := Real.exp_add _ _
  have hf' (ω : Site → Bool) : Continuous fun ζ => f (ω, ζ) := continuous_local (hf.right ω)
  have hY : 0 < ∫ ζ, Y ζ ∂Q.toMeasure := integral_exp_pos (Frozen.integral_test _ cY)
  have hin (ω : Site → Bool) :
      ∫ ζ, f (ω, ζ) ∂(single β s v (amplitude E.q (swirlAt E x θ η))).toMeasure =
        (∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure) / ∫ ζ, Y ζ ∂Q.toMeasure := by
    rw [amplitude_swirlAt]
    exact integral_update hβ (amplitude_nonneg _ _) v x (abs_nonneg _) (hf' ω)
  have hsupp : Reads (A ∪ star x) fun p => f p * Y p.2 := by
    refine (hf.mono Finset.subset_union_left).map₂ (g := fun p => Y p.2) ?_ (· * ·)
    intro p q h
    have h1 (y : Site) (hy : y ∈ star x) := (h y (Finset.mem_union_right _ hy)).2
    simp only [Y, tension]
    rw [h1 x (Finset.mem_insert_self _ _),
      Finset.sum_congr rfl fun y hy => by rw [h1 y (Finset.mem_insert_of_mem hy)]]
  have cin : Continuous fun ω => ∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure :=
    continuous_local (hsupp.left_integral Q)
  have cin' : Continuous fun ω => (∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure) / ∫ ζ, Y ζ ∂Q.toMeasure :=
    cin.div_const _
  rw [integral_pair hf]
  simp only [hin]
  rw [amplitude_swirlAt, integral_update hβ (amplitude_nonneg _ _) v x (abs_nonneg _) cin']
  have h1 : ∫ p, Real.exp (Δ p) ∂pairLaw β s E v η =
      (∫ ω, X ω ∂P.toMeasure) * ∫ ζ, Y ζ ∂Q.toMeasure := by
    simp only [hΔ]
    exact integral_prod_mul X Y
  have h2 : ∫ p, f p * Real.exp (Δ p) ∂pairLaw β s E v η =
      ∫ ω, (∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure) * X ω ∂P.toMeasure := by
    have hi : Integrable (fun p => f p * Real.exp (Δ p)) (pairLaw β s E v η) := by
      obtain ⟨M, hM, hfM⟩ := hf.exists_bound
      have hcont : Continuous fun p : Tables => f p * Real.exp (Δ p) := by
        simp only [hΔ]
        exact hf.continuous.mul ((cX.comp continuous_fst).mul (cY.comp continuous_snd))
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_prod _ hi).trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    dsimp only
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    dsimp only
    rw [hΔ]
    ring
  rw [h1, h2]
  simp only [div_mul_eq_mul_div]
  rw [integral_div, div_div, mul_comm (∫ ζ, Y ζ ∂Q.toMeasure)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
