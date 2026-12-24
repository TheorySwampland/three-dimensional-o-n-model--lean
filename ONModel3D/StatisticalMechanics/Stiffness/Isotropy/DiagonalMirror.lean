module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection

/-! Reflection positivity of the twist kernel in a diagonal plane. The bonds
along the two axes that leave a site into the upper side are exchanged by the
reflection with a change of sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState diagonalReflection)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

private theorem integral_four {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h k : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (a b c d : ℝ) : (∫ ω, a * f ω - b * g ω - c * h ω + d * k ω ∂μ) =
      a * (∫ ω, f ω ∂μ) - b * (∫ ω, g ω ∂μ) - c * (∫ ω, h ω ∂μ) + d * ∫ ω, k ω ∂μ := by
  have i₁ : Integrable (fun ω => a * f ω - b * g ω) μ := (hf.const_mul a).sub (hg.const_mul b)
  have i₂ : Integrable (fun ω => a * f ω - b * g ω - c * h ω) μ := i₁.sub (hh.const_mul c)
  rw [integral_add i₂ (hk.const_mul d), integral_sub i₁ (hh.const_mul c),
    integral_sub (hf.const_mul a) (hg.const_mul b)]
  simp only [integral_const_mul]

/-- Exchange of the first two coordinates. -/
def exchange (x : Site) : Site := ![x 1, x 0, x 2]

private theorem pair_diagonal (hr : IsReflectionPositiveState ν.toMeasure) {x y : Site}
    (hx : x 1 ≤ x 0) (hy : y 1 ≤ y 0) (a b a' b' : ℝ) :
    (∫ σ, (a * current β T 0 x (σ ∘ exchange) -
        b * current β T 1 (x - Pi.single 1 1) (σ ∘ exchange)) *
      (a' * current β T 0 y σ - b' * current β T 1 (y - Pi.single 1 1) σ) ∂ν.toMeasure) =
      -(a * a' * twist β ν T T 1 0 (y - exchange x)) +
        a * b' * twist β ν T T 1 1 (y - exchange x - Pi.single 1 1) +
        b * a' * twist β ν T T 0 0 (y - exchange x + Pi.single 0 1) -
        b * b' * twist β ν T T 0 1 (y - exchange x + Pi.single 0 1 - Pi.single 1 1) := by
  have h₁ : y - exchange x - Pi.single 1 1 ≠ 0 := fun h => by
    have h₀ : y 0 - x 1 - 0 = 0 := congrFun h 0
    have h₁ : y 1 - x 0 - 1 = 0 := congrFun h 1
    omega
  have h₂ : y - exchange x + Pi.single 0 1 ≠ 0 := fun h => by
    have h₀ : y 0 - x 1 + 1 = 0 := congrFun h 0
    have h₁ : y 1 - x 0 + 0 = 0 := congrFun h 1
    omega
  rw [twist_off (by simp), twist_off (by simp [h₁]), twist_off (by simp [h₂]), twist_off (by simp)]
  have e₀ (σ : SpinConfiguration N) : current β T 0 x (σ ∘ exchange) =
      current β T 1 (exchange x) σ := by
    have hs : exchange (x + Pi.single 0 1) = exchange x + Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp [exchange]
    unfold current
    rw [Function.comp_apply, Function.comp_apply, hs]
  have e₁ (σ : SpinConfiguration N) : current β T 1 (x - Pi.single 1 1) (σ ∘ exchange) =
      current β T 0 (exchange x - Pi.single 0 1) σ := by
    have hs : exchange (x - Pi.single 1 1) = exchange x - Pi.single 0 1 := by
      funext i
      fin_cases i <;> simp [exchange]
    unfold current
    rw [Function.comp_apply, Function.comp_apply, sub_add_cancel, hs, sub_add_cancel]
  simp only [e₀, e₁]
  have hi (i j : Fin 3) (u v : Site) : Integrable
      (fun σ : SpinConfiguration N => current β T i u σ * current β T j v σ) ν.toMeasure :=
    integrable_of_continuous ((continuous_current i u).mul (continuous_current j v))
  have hc (i j : Fin 3) (u v : Site) := integral_currents (β := β) (T := T) (S := T) hr.stationary i j u v
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_))
    ((integral_four (hi 1 0 (exchange x) y) (hi 1 1 (exchange x) (y - Pi.single 1 1))
      (hi 0 0 (exchange x - Pi.single 0 1) y)
      (hi 0 1 (exchange x - Pi.single 0 1) (y - Pi.single 1 1))
      (a * a') (a * b') (b * a') (b * b')).trans ?_)
  · dsimp only
    ring
  · rw [hc, hc, hc, hc,
      show y - Pi.single 1 1 - exchange x = y - exchange x - Pi.single 1 1 by abel,
      show y - (exchange x - Pi.single 0 1) = y - exchange x + Pi.single 0 1 by abel,
      show y - Pi.single 1 1 - (exchange x - Pi.single 0 1) =
        y - exchange x + Pi.single 0 1 - Pi.single 1 1 by abel]
    ring

/-- Positivity across the plane `x₀ = x₁` for the bonds entering the upper side. -/
def DiagonalPositive (K : Fin 3 → Fin 3 → Site → ℝ) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (x : ι → Site), (∀ i ∈ S, x i 1 ≤ x i 0) → ∀ a b : ι → ℝ,
    0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      (-(a i * a j * K 1 0 (x j - exchange (x i))) +
        a i * b j * K 1 1 (x j - exchange (x i) - Pi.single 1 1) +
        b i * a j * K 0 0 (x j - exchange (x i) + Pi.single 0 1) -
        b i * b j * K 0 1 (x j - exchange (x i) + Pi.single 0 1 - Pi.single 1 1))

theorem diagonal_positive (hr : IsReflectionPositiveState ν.toMeasure) :
    DiagonalPositive (twist β ν T T) := by
  intro ι S x hS a b
  have hθ : diagonalReflection 0 1 (-1) 0 = exchange := by
    funext x i
    fin_cases i <;> simp [diagonalReflection, exchange]
  let J (i : ι) (σ : SpinConfiguration N) : ℝ :=
    a i * current β T 0 (x i) σ - b i * current β T 1 (x i - Pi.single 1 1) σ
  let A (i : ι) : Finset Site := {x i, x i + Pi.single 0 1, x i - Pi.single 1 1}
  have hJ (i : ι) : Continuous (J i) :=
    (continuous_const.mul (continuous_current 0 (x i))).sub
      (continuous_const.mul (continuous_current 1 _))
  have hd (i : ι) : DependsOn (J i) (A i) := by
    intro σ τ hs
    have h₀ := current_dependsOn (β := β) (T := T) 0 (x i) fun z hz => hs z (by
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz ⊢
      tauto)
    have h₁ := current_dependsOn (β := β) (T := T) 1 (x i - Pi.single 1 1) fun z hz => hs z (by
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, sub_add_cancel] at hz ⊢
      tauto)
    simp only [J, h₀, h₁]
  have hA : ∀ i ∈ S, ∀ z ∈ A i, z ∈ {z : Site | 0 ≤ z 0 + -1 * z 1} := by
    intro i hi z hz
    have := hS i hi
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp <;> omega
  have h := reflected_form (hr.diagonal 0 1 (by decide) (-1) (.inr rfl) 0) (continuous_reindex _) S
    J hJ A hd hA
  rw [hθ] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
  exact pair_diagonal hr (hS i hi) (hS j hj) (a i) (b i) (a j) (b j)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
