module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Polynomial readings of finitely many spins and the rotations of one
plane acting on them, center-kernel/projection.md, lines 60–100. The
integration by parts formula is applied to polynomials times the
exponential of a polynomial action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory LeeYang PhaseDiagram MvPolynomial
open LayerBridge.Capacity (turn Changes generator hasDerivAt_turn_coord variation turn_zero
  continuous_turn integral_turn)
open PhaseDiagram.Length (pole_apply inner_pole)

abbrev Poly (I : Type*) (N : ℕ+) := MvPolynomial (I × Fin N) ℝ

variable {I : Type*} {N : ℕ+} {a b j : Fin N} {r : I → ℝ}

/-- The value of a polynomial at a spin configuration. -/
def ev (p : Poly I N) (σ : I → Spin N) : ℝ := eval (fun x => (σ x.1).val x.2) p

@[simp] theorem ev_add (p q : Poly I N) (σ : I → Spin N) : ev (p + q) σ = ev p σ + ev q σ :=
  map_add _ _ _

@[simp] theorem ev_sub (p q : Poly I N) (σ : I → Spin N) : ev (p - q) σ = ev p σ - ev q σ :=
  map_sub _ _ _

@[simp] theorem ev_neg (p : Poly I N) (σ : I → Spin N) : ev (-p) σ = -ev p σ := map_neg _ _

@[simp] theorem ev_mul (p q : Poly I N) (σ : I → Spin N) : ev (p * q) σ = ev p σ * ev q σ :=
  map_mul _ _ _

@[simp] theorem ev_pow (p : Poly I N) (n : ℕ) (σ : I → Spin N) : ev (p ^ n) σ = ev p σ ^ n :=
  map_pow _ _ _

@[simp] theorem ev_zero (σ : I → Spin N) : ev (0 : Poly I N) σ = 0 := map_zero _

@[simp] theorem ev_one (σ : I → Spin N) : ev (1 : Poly I N) σ = 1 := map_one _

@[simp] theorem ev_C (c : ℝ) (σ : I → Spin N) : ev (C c : Poly I N) σ = c := eval_C _

@[simp] theorem ev_smul (c : ℝ) (p : Poly I N) (σ : I → Spin N) : ev (c • p) σ = c * ev p σ :=
  smul_eval _ _ _

@[simp] theorem ev_X (x : I × Fin N) (σ : I → Spin N) : ev (X x) σ = (σ x.1).val x.2 := eval_X _

@[simp] theorem ev_sum {ι : Type*} (s : Finset ι) (p : ι → Poly I N) (σ : I → Spin N) :
    ev (∑ k ∈ s, p k) σ = ∑ k ∈ s, ev (p k) σ := map_sum _ _ _

theorem continuous_ev (p : Poly I N) : Continuous (ev p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [funext (ev_C c)] using (continuous_const : Continuous fun _ : I → Spin N => c)
  | add p q hp hq => exact (hp.add hq).congr fun σ => (ev_add p q σ).symm
  | mul_X p x hp =>
    refine (hp.mul ((EuclideanSpace.proj x.2).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x.1)))).congr fun σ => ?_
    rw [ev_mul, ev_X]
    rfl

theorem abs_ev_X_le (x : I × Fin N) (σ : I → Spin N) : |ev (X x) σ| ≤ 1 := by
  rw [ev_X]
  refine (PiLp.norm_apply_le (σ x.1).val x.2).trans_eq ?_
  exact norm_eq_of_mem_sphere _

/-- The derivation given by rotating the plane of `a` and `j` at speed `r`. -/
def rot (a j : Fin N) (r : I → ℝ) : Derivation ℝ (Poly I N) (Poly I N) :=
  mkDerivation ℝ fun x =>
    if x.2 = j then C (r x.1) * X (x.1, a) else
      if x.2 = a then -(C (r x.1) * X (x.1, j)) else 0

theorem rot_X_target (i : I) : rot a j r (X (i, j)) = C (r i) * X (i, a) := by
  rw [rot, mkDerivation_X, ite_eq_left rfl]

theorem rot_X_source (haj : a ≠ j) (i : I) : rot a j r (X (i, a)) = -(C (r i) * X (i, j)) := by
  rw [rot, mkDerivation_X, ite_eq_right haj, ite_eq_left rfl]

theorem rot_X_other {k : Fin N} (hj : k ≠ j) (ha : k ≠ a) (i : I) :
    rot a j r (X (i, k)) = 0 := by
  rw [rot, mkDerivation_X, ite_eq_right hj, ite_eq_right ha]

theorem changes_ev (haj : a ≠ j) (r : I → ℝ) (p : Poly I N) :
    Changes a j r (ev p) (ev (rot a j r p)) := by
  intro t σ
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [ev_C]
    rw [show rot a j r (C c) = 0 from (rot a j r).map_algebraMap c, ev_zero]
    exact hasDerivAt_const t c
  | add p q hp hq =>
    simp only [ev_add, map_add]
    exact hp.add hq
  | mul_X p x hp =>
    have hx : HasDerivAt (fun z => ev (X x) (turn a j r z σ))
        (ev (rot a j r (X x)) (turn a j r t σ)) t := by
      obtain ⟨i, k⟩ := x
      simp only [ev_X]
      refine (hasDerivAt_turn_coord a j k r t σ i).congr_deriv ?_
      by_cases hj : k = j
      · subst hj
        simp [rot_X_target, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply,
          haj.symm]
      by_cases ha : k = a
      · subst ha
        simp [rot_X_source haj, generator, Infrared.planeGenerator_apply, inner_pole, pole_apply,
          haj]
      · simp [rot_X_other hj ha, generator, Infrared.planeGenerator_apply, pole_apply, hj, ha]
    have h := hp.mul hx
    simp only [ev_mul, Derivation.leibniz, smul_eq_mul, ev_add] at h ⊢
    exact h.congr_deriv (by ring)

variable [Fintype I]

theorem mean_rot (haj : a ≠ j) (r : I → ℝ) (S p : Poly I N) :
    mean (ev S) (ev (rot a j r p)) = -mean (ev S) (fun σ => ev p σ * ev (rot a j r S) σ) :=
  variation (continuous_ev S) (continuous_ev _) (continuous_ev p) (continuous_ev _)
    (changes_ev haj r S) (changes_ev haj r p)

theorem integral_rot (haj : a ≠ j) (r : I → ℝ) (p : Poly I N) :
    ∫ σ, ev (rot a j r p) σ ∂prior I N = 0 := by
  have h := mean_rot haj r (0 : Poly I N) p
  simpa [mean, partition, funext (ev_zero (I := I) (N := N))] using h

theorem integrable_ev_mul (p : Poly I N) {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Integrable (fun σ => ev p σ * F σ) (prior I N) :=
  ((continuous_ev p).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_ev (p : Poly I N) : Integrable (ev p) (prior I N) :=
  (continuous_ev p).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_congr_ev {p q : Poly I N} (h : ∀ σ, ev p σ = ev q σ) :
    ∫ σ, ev p σ ∂prior I N = ∫ σ, ev q σ ∂prior I N :=
  integral_congr_ae (Filter.Eventually.of_forall h)

theorem integral_ev_add (p q : Poly I N) : ∫ σ, ev (p + q) σ ∂prior I N =
    ∫ σ, ev p σ ∂prior I N + ∫ σ, ev q σ ∂prior I N := by
  simp only [ev_add]
  exact integral_add (integrable_ev p) (integrable_ev q)

theorem integral_ev_smul (c : ℝ) (p : Poly I N) :
    ∫ σ, ev (c • p) σ ∂prior I N = c * ∫ σ, ev p σ ∂prior I N := by
  simp only [ev_smul, integral_const_mul]

theorem integrable_sq (p : Poly I N) : Integrable (fun σ => ev p σ ^ 2) (prior I N) :=
  (integrable_ev (p ^ 2)).congr (Filter.Eventually.of_forall fun σ => ev_pow p 2 σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
