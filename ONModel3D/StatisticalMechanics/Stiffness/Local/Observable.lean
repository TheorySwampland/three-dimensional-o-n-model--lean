module

public import NonGaussianQFT.Deletion.DSSInfluence
public import Mathlib.Logic.Function.DependsOn
import NonzeroQFT.SelectionAssociationFinite
import Mathlib.Tactic.Linarith

/-! Covariances in a finite Ising ferromagnet with arbitrary site fields. The
energy counts ordered pairs, `∑ u, ∑ v, J u v σ_u σ_v`, as in `DSS.hamiltonian`,
so a symmetric pair coupling enters as half of its value. A bounded observable
of finitely many spins becomes increasing after adding a multiple of these
spins. Its covariances and its change with the field are therefore controlled
by the two-point functions and the means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {h k : V → ℝ} {f g : (V → Bool) → ℝ}

/-- The covariance of two observables. -/
def cov (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) : ℝ :=
  average J h (fun σ => f σ * g σ) - average J h f * average J h g

/-- The truncated two-point function of the signs. -/
def truncated (J : V → V → ℝ) (h : V → ℝ) (i j : V) : ℝ :=
  correlation J h i j - mean J h i * mean J h j

theorem truncated_eq_cov (J : V → V → ℝ) (h : V → ℝ) (i j : V) :
    truncated J h i j = cov J h (fun σ => sgn (σ i)) (fun σ => sgn (σ j)) := rfl

theorem average_const_mul (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f : (V → Bool) → ℝ) :
    average J h (fun σ => c * f σ) = c * average J h f := by
  simp only [average, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem average_sum {ι : Type*} (J : V → V → ℝ) (h : V → ℝ) (s : Finset ι)
    (f : ι → (V → Bool) → ℝ) :
    average J h (fun σ => ∑ x ∈ s, f x σ) = ∑ x ∈ s, average J h (f x) := by
  simp only [average, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem average_le_average (hfg : ∀ σ, f σ ≤ g σ) : average J h f ≤ average J h g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (hfg σ) (mass_pos J h σ).le) (part_pos J h).le

theorem abs_average_le {B : ℝ} (hf : ∀ σ, |f σ| ≤ B) : |average J h f| ≤ B := by
  rw [abs_le]
  constructor
  · rw [← average_const J h (-B)]
    exact average_le_average fun σ => (abs_le.mp (hf σ)).1
  · rw [← average_const J h B]
    exact average_le_average fun σ => (abs_le.mp (hf σ)).2

theorem cov_add_left (J : V → V → ℝ) (h : V → ℝ) (f f' g : (V → Bool) → ℝ) :
    cov J h (fun σ => f σ + f' σ) g = cov J h f g + cov J h f' g := by
  simp only [cov, add_mul, average_add]
  ring

theorem cov_comm (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    cov J h f g = cov J h g f := by
  simp only [cov, mul_comm]

theorem cov_const_mul_left (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : (V → Bool) → ℝ) :
    cov J h (fun σ => c * f σ) g = c * cov J h f g := by
  simp only [cov, mul_assoc, average_const_mul]
  ring

theorem cov_add_right (J : V → V → ℝ) (h : V → ℝ) (f g g' : (V → Bool) → ℝ) :
    cov J h f (fun σ => g σ + g' σ) = cov J h f g + cov J h f g' := by
  rw [cov_comm, cov_add_left, cov_comm J h g, cov_comm J h g']

theorem cov_const_mul_right (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : (V → Bool) → ℝ) :
    cov J h f (fun σ => c * g σ) = c * cov J h f g := by
  rw [cov_comm, cov_const_mul_left, cov_comm]

theorem cov_neg_left (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    cov J h (fun σ => -f σ) g = -cov J h f g := by
  simpa only [neg_one_mul] using cov_const_mul_left J h (-1) f g

theorem cov_neg_right (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    cov J h f (fun σ => -g σ) = -cov J h f g := by
  rw [cov_comm, cov_neg_left, cov_comm]

theorem cov_sum_left {ι : Type*} (J : V → V → ℝ) (h : V → ℝ) (s : Finset ι)
    (f : ι → (V → Bool) → ℝ) (g : (V → Bool) → ℝ) :
    cov J h (fun σ => ∑ x ∈ s, f x σ) g = ∑ x ∈ s, cov J h (f x) g := by
  simp only [cov, Finset.sum_mul, average_sum, Finset.sum_sub_distrib]

theorem cov_sum_right {ι : Type*} (J : V → V → ℝ) (h : V → ℝ) (s : Finset ι)
    (f : ι → (V → Bool) → ℝ) (g : (V → Bool) → ℝ) :
    cov J h g (fun σ => ∑ x ∈ s, f x σ) = ∑ x ∈ s, cov J h g (f x) := by
  simp only [cov_comm J h g, cov_sum_left]

/-- Positive association for an arbitrary real field. -/
theorem cov_nonneg (hJ : ∀ u v, 0 ≤ J u v) (hf : Monotone f) (hg : Monotone g) :
    0 ≤ cov J h f g := by
  have H := ConstructiveQFT.Model.Ising3D.ScalingLimit.sum_mul_le_of_logSupermodular
    (fun σ => (mass_pos J h σ).le) (mass_lattice J hJ h) hf hg
  have hz := part_pos J h
  rw [cov, sub_nonneg, average, average, average, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hz hz) hz]
  have H' := mul_le_mul_of_nonneg_right H hz.le
  simp only [part, mul_comm (mass J h _)] at H' ⊢
  linarith only [H']

theorem truncated_nonneg (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ) (i j : V) :
    0 ≤ truncated J h i j :=
  cov_nonneg hJ (fun _ _ hs => sgn_mono (hs i)) (fun _ _ hs => sgn_mono (hs j))

/-- The mean of an increasing observable increases with the field. -/
theorem average_mono (hJ : ∀ u v, 0 ≤ J u v) (hhk : h ≤ k) (hf : Monotone f) :
    average J h f ≤ average J k f := by
  let r (σ : V → Bool) : ℝ := Real.exp (∑ v, (k v - h v) * sgn (σ v))
  have hr : Monotone r := fun σ τ hs => Real.exp_le_exp.mpr (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (sgn_mono (hs v)) (sub_nonneg.mpr (hhk v)))
  have hw (σ : V → Bool) : mass J k σ = mass J h σ * r σ := by
    conv_lhs => rw [show k = h + (k - h) by abel, mass_field_add]
    rfl
  have H := cov_nonneg (h := h) hJ hf hr
  have hz := part_pos J h
  have hp : 0 < average J h r := div_pos (Finset.sum_pos (fun σ _ =>
    mul_pos (mass_pos J h σ) (Real.exp_pos _)) Finset.univ_nonempty) hz
  have he : average J k f = average J h (fun σ => f σ * r σ) / average J h r := by
    have hz' : ∑ σ, mass J h σ ≠ 0 := hz.ne'
    simp only [average, part, hw]
    rw [div_div_div_cancel_right₀ hz']
    simp only [mul_comm (f _), mul_assoc]
  rw [he, le_div_iff₀ hp]
  exact sub_nonneg.mp H

/-- A bounded observable of the spins in `A` is dominated by their sum. -/
theorem monotone_add_sum {W : Type*} {A : Finset W} {f : (W → Bool) → ℝ} {B : ℝ}
    (hA : DependsOn f (A : Set W)) (hB : ∀ σ, |f σ| ≤ B) :
    Monotone fun σ => B * ∑ i ∈ A, sgn (σ i) + f σ := by
  intro σ τ hs
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB σ)
  by_cases he : ∀ i ∈ A, σ i = τ i
  · have hf : f σ = f τ := hA fun i hi => he i hi
    simp only [hf, Finset.sum_congr rfl fun i hi => congrArg sgn (he i hi), le_refl]
  push Not at he
  obtain ⟨i, hi, hn⟩ := he
  have hv : sgn (σ i) + 2 ≤ sgn (τ i) := by
    have hi' := hs i
    revert hn hi'
    cases σ i <;> cases τ i <;> norm_num [sgn]
  have hd : ∑ i ∈ A, sgn (σ i) + 2 ≤ ∑ i ∈ A, sgn (τ i) := by
    rw [← Finset.add_sum_erase A _ hi, ← Finset.add_sum_erase A (fun i => sgn (τ i)) hi]
    have := Finset.sum_le_sum fun j (_ : j ∈ A.erase i) => sgn_mono (hs j)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hd h0
  have h2 := (abs_le.mp (hB σ)).2
  have h3 := (abs_le.mp (hB τ)).1
  change B * _ + f σ ≤ B * _ + f τ
  linarith

theorem dependsOn_neg {W : Type*} {A : Set W} {f : (W → Bool) → ℝ} (hA : DependsOn f A) :
    DependsOn (fun σ => -f σ) A := fun _ _ he => congrArg _ (hA he)

/-- A covariance of two bounded local observables is bounded by the
truncated two-point functions between their supports. -/
theorem abs_cov_le (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ) {A D : Finset V} {B C : ℝ}
    (hA : DependsOn f (A : Set V)) (hf : ∀ σ, |f σ| ≤ B)
    (hD : DependsOn g (D : Set V)) (hg : ∀ σ, |g σ| ≤ C) :
    |cov J h f g| ≤ B * C * ∑ i ∈ A, ∑ j ∈ D, truncated J h i j := by
  let F (σ : V → Bool) : ℝ := B * ∑ i ∈ A, sgn (σ i)
  let G (σ : V → Bool) : ℝ := C * ∑ i ∈ D, sgn (σ i)
  have hFG : cov J h F G = B * C * ∑ i ∈ A, ∑ j ∈ D, truncated J h i j := by
    simp only [F, G, cov_const_mul_left, cov_const_mul_right, cov_sum_left, cov_sum_right,
      truncated_eq_cov, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_comm, mul_left_comm]
  have h1 := cov_nonneg (h := h) hJ (monotone_add_sum hA hf) (monotone_add_sum hD hg)
  have h2 := cov_nonneg (h := h) hJ
    (monotone_add_sum (dependsOn_neg hA) fun σ => by rw [abs_neg]; exact hf σ)
    (monotone_add_sum (dependsOn_neg hD) fun σ => by rw [abs_neg]; exact hg σ)
  have h3 := cov_nonneg (h := h) hJ (monotone_add_sum hA hf)
    (monotone_add_sum (dependsOn_neg hD) fun σ => by rw [abs_neg]; exact hg σ)
  have h4 := cov_nonneg (h := h) hJ
    (monotone_add_sum (dependsOn_neg hA) fun σ => by rw [abs_neg]; exact hf σ)
    (monotone_add_sum hD hg)
  simp only [cov_add_left, cov_add_right, cov_neg_left, cov_neg_right] at h1 h2 h3 h4
  rw [← hFG, abs_le]
  constructor <;> dsimp only [F, G] <;> linarith

/-- The change of a bounded local observable under an increase of the field. -/
theorem abs_average_sub_le (hJ : ∀ u v, 0 ≤ J u v) (hhk : h ≤ k) {A : Finset V} {B : ℝ}
    (hA : DependsOn f (A : Set V)) (hf : ∀ σ, |f σ| ≤ B) :
    |average J k f - average J h f| ≤ B * ∑ i ∈ A, (mean J k i - mean J h i) := by
  have h1 := average_mono hJ hhk (monotone_add_sum hA hf)
  have h2 := average_mono hJ hhk
    (monotone_add_sum (dependsOn_neg hA) fun σ => by rw [abs_neg]; exact hf σ)
  have hn (l : V → ℝ) : average J l (fun σ => -f σ) = -average J l f := by
    simpa only [neg_one_mul] using average_const_mul J l (-1) f
  simp only [average_add, average_const_mul, average_sum, hn] at h1 h2
  simp only [mean, Finset.sum_sub_distrib, mul_sub]
  rw [abs_le]
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
