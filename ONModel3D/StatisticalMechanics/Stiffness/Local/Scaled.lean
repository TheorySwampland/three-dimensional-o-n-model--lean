module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Griffiths
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! An Ising model for spins of variable length `a_i`. The pair coupling is
`J_ij a_i a_j` and the field is `ℓ_i a_i`. The partition function satisfies the
lattice condition in the lengths, and all means are explicit smooth functions
of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ a b : V → ℝ}

/-- The couplings of spins of length `a`. -/
def scaled (J : V → V → ℝ) (a : V → ℝ) (i j : V) : ℝ := J i j * (a i * a j)

/-- The field on spins of length `a`. -/
def scaledField (ℓ a : V → ℝ) (i : V) : ℝ := ℓ i * a i

omit [Fintype V] in
theorem scaled_nonneg (hJ : ∀ i j, 0 ≤ J i j) (ha : ∀ i, 0 ≤ a i) (i j : V) :
    0 ≤ scaled J a i j := mul_nonneg (hJ i j) (mul_nonneg (ha i) (ha j))

omit [Fintype V] in
theorem scaledField_nonneg (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i) (i : V) :
    0 ≤ scaledField ℓ a i := mul_nonneg (hℓ i) (ha i)

omit [Fintype V] in
theorem scaled_mono (hJ : ∀ i j, 0 ≤ J i j) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (i j : V) :
    scaled J a i j ≤ scaled J b i j :=
  mul_le_mul_of_nonneg_left (mul_le_mul (hab i) (hab j) (ha j) ((ha i).trans (hab i))) (hJ i j)

omit [Fintype V] in
theorem scaledField_mono (hℓ : ∀ i, 0 ≤ ℓ i) (hab : ∀ i, a i ≤ b i) (i : V) :
    scaledField ℓ a i ≤ scaledField ℓ b i := mul_le_mul_of_nonneg_left (hab i) (hℓ i)

private theorem product_lattice (x y x' y' : ℝ) :
    x * y - min x x' * min y y' ≤ max x x' * max y y' - x' * y' := by
  rcases le_total x x' with h | h <;> rcases le_total y y' with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

/-- Increasing differences of the log partition function in the lengths. -/
theorem part_scaled_lattice (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    part (scaled J a) (scaledField ℓ a) * part (scaled J b) (scaledField ℓ b) ≤
      part (scaled J (a ⊓ b)) (scaledField ℓ (a ⊓ b)) *
        part (scaled J (a ⊔ b)) (scaledField ℓ (a ⊔ b)) := by
  have hab (i : V) : 0 ≤ (a ⊓ b) i := le_inf (ha i) (hb i)
  refine part_mul_le (scaled_nonneg hJ hab) (scaledField_nonneg hℓ hab)
    (scaled_mono hJ hab fun _ => inf_le_left) (scaledField_mono hℓ fun _ => inf_le_left)
    (scaled_mono hJ hab fun _ => inf_le_right) (scaledField_mono hℓ fun _ => inf_le_right)
    (fun i j => ?_) fun i => ?_
  · simp only [scaled, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (product_lattice (a i) (a j) (b i) (b j)) (hJ i j)
  · simp only [scaledField, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ i)
    have := min_add_max (a i) (b i)
    simp only [Pi.inf_apply, Pi.sup_apply]
    linarith

/-- The derivative of the energy in the length at `i`. -/
def pull (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) (σ : V → Bool) : ℝ :=
  sgn (σ i) * (∑ j, (J i j + J j i) * (a j * sgn (σ j)) + ℓ i)

theorem hamiltonian_scaled (J : V → V → ℝ) (ℓ a : V → ℝ) (σ : V → Bool) :
    hamiltonian (scaled J a) (scaledField ℓ a) σ =
      ∑ i, ∑ j, J i j * ((a i * sgn (σ i)) * (a j * sgn (σ j))) + ∑ i, ℓ i * (a i * sgn (σ i)) := by
  simp only [hamiltonian, scaled, scaledField]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem hasDerivAt_hamiltonian (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) (σ : V → Bool) :
    HasDerivAt (fun s => hamiltonian (scaled J (Function.update a i s))
      (scaledField ℓ (Function.update a i s)) σ) (pull J ℓ a i σ) (a i) := by
  have hx (j : V) : HasDerivAt (fun s => Function.update a i s j * sgn (σ j))
      (if j = i then sgn (σ i) else 0) (a i) := by
    by_cases hj : j = i
    · subst hj
      simpa using (hasDerivAt_id (a j)).mul_const (sgn (σ j))
    · simpa [hj] using hasDerivAt_const (a i) (a j * sgn (σ j))
  simp only [hamiltonian_scaled]
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
      ((hx j).fun_mul (hx l)).const_mul (J j l)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hx j).const_mul (ℓ j)
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [Function.update_eq_self, mul_add, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun j l => if j = i then J j l * (sgn (σ i) * (a l * sgn (σ l))) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, pull, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- The unnormalized expectation in lengths `a`. -/
def moment (J : V → V → ℝ) (ℓ a : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ σ, mass (scaled J a) (scaledField ℓ a) σ * f σ

theorem hasDerivAt_moment (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) (f : (V → Bool) → ℝ) :
    HasDerivAt (fun s => moment J ℓ (Function.update a i s) f)
      (moment J ℓ a fun σ => f σ * pull J ℓ a i σ) (a i) := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
    ((hasDerivAt_hamiltonian J ℓ a i σ).exp.mul_const (f σ))
  refine h1.congr_deriv (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [Function.update_eq_self, mass]
  ring

/-- The derivative of a mean in one length is a covariance. -/
theorem hasDerivAt_average (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) (f : (V → Bool) → ℝ) :
    HasDerivAt (fun s => average (scaled J (Function.update a i s))
      (scaledField ℓ (Function.update a i s)) f)
      (cov (scaled J a) (scaledField ℓ a) f (pull J ℓ a i)) (a i) := by
  have hZ : HasDerivAt (fun s => part (scaled J (Function.update a i s))
      (scaledField ℓ (Function.update a i s)))
      (∑ σ, mass (scaled J a) (scaledField ℓ a) σ * pull J ℓ a i σ) (a i) := by
    have h1 := hasDerivAt_moment J ℓ a i fun _ => 1
    simpa only [moment, mul_one, one_mul, part] using h1
  have h2 := (hasDerivAt_moment J ℓ a i f).fun_div hZ (part_pos _ _).ne'
  refine h2.congr_deriv ?_
  simp only [Function.update_eq_self, cov, average, moment]
  have hz := (part_pos (scaled J a) (scaledField ℓ a)).ne'
  field_simp

theorem hasDerivAt_log_part (J : V → V → ℝ) (ℓ a : V → ℝ) (i : V) :
    HasDerivAt (fun s => Real.log (part (scaled J (Function.update a i s))
      (scaledField ℓ (Function.update a i s))))
      (average (scaled J a) (scaledField ℓ a) (pull J ℓ a i)) (a i) := by
  have h1 := hasDerivAt_moment J ℓ a i fun _ => 1
  have h2 : HasDerivAt (fun s => part (scaled J (Function.update a i s))
      (scaledField ℓ (Function.update a i s)))
      (∑ σ, mass (scaled J a) (scaledField ℓ a) σ * pull J ℓ a i σ) (a i) := by
    simpa only [moment, mul_one, one_mul, part] using h1
  have h3 := h2.log (part_pos _ _).ne'
  simpa only [Function.update_eq_self, average] using h3

theorem continuous_mass_scaled (J : V → V → ℝ) (ℓ : V → ℝ) (σ : V → Bool) :
    Continuous fun a : V → ℝ => mass (scaled J a) (scaledField ℓ a) σ := by
  simp only [mass, hamiltonian_scaled]
  fun_prop

theorem continuous_moment (J : V → V → ℝ) (ℓ : V → ℝ) {f : (V → ℝ) → (V → Bool) → ℝ}
    (hf : ∀ σ, Continuous fun a => f a σ) : Continuous fun a => moment J ℓ a (f a) :=
  continuous_finsetSum _ fun σ _ => (continuous_mass_scaled J ℓ σ).mul (hf σ)

theorem continuous_part_scaled (J : V → V → ℝ) (ℓ : V → ℝ) :
    Continuous fun a => part (scaled J a) (scaledField ℓ a) :=
  continuous_finsetSum _ fun σ _ => continuous_mass_scaled J ℓ σ

theorem continuous_average_scaled (J : V → V → ℝ) (ℓ : V → ℝ)
    {f : (V → ℝ) → (V → Bool) → ℝ} (hf : ∀ σ, Continuous fun a => f a σ) :
    Continuous fun a => average (scaled J a) (scaledField ℓ a) (f a) :=
  (continuous_moment J ℓ hf).div (continuous_part_scaled J ℓ) fun _ => (part_pos _ _).ne'

theorem continuous_pull (J : V → V → ℝ) (ℓ : V → ℝ) (i : V) (σ : V → Bool) :
    Continuous fun a => pull J ℓ a i σ := by
  unfold pull
  fun_prop

theorem continuous_cov_scaled (J : V → V → ℝ) (ℓ : V → ℝ)
    {f g : (V → ℝ) → (V → Bool) → ℝ} (hf : ∀ σ, Continuous fun a => f a σ)
    (hg : ∀ σ, Continuous fun a => g a σ) :
    Continuous fun a => cov (scaled J a) (scaledField ℓ a) (f a) (g a) :=
  (continuous_average_scaled J ℓ fun σ => (hf σ).mul (hg σ)).sub
    ((continuous_average_scaled J ℓ hf).mul (continuous_average_scaled J ℓ hg))

/-- Covariances with `pull` are nonnegative for monomials of degree one. -/
theorem cov_pull_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (i j : V) : 0 ≤ cov (scaled J a) (scaledField ℓ a) (fun σ => sgn (σ j)) (pull J ℓ a i) := by
  have hJ' := scaled_nonneg hJ ha
  have hℓ' := scaledField_nonneg hℓ ha
  have e : pull J ℓ a i = fun σ => ∑ l, (J i l + J l i) * a l * (sgn (σ i) * sgn (σ l)) +
      ℓ i * sgn (σ i) := by
    funext σ
    rw [pull, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring
  rw [e, cov_add_right, cov_sum_right, cov_const_mul_right]
  refine add_nonneg (Finset.sum_nonneg fun l _ => ?_)
    (mul_nonneg (hℓ i) (truncated_nonneg hJ' _ j i))
  rw [cov_const_mul_right]
  exact mul_nonneg (mul_nonneg (add_nonneg (hJ i l) (hJ l i)) (ha l))
    (cov_one_two_nonneg hJ' hℓ' j i l)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
