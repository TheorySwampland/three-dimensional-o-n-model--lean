module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite sparse observation channel. An unobserved site has record
`none`, and the two observed signs are `some true` and `some false`.
The raw success probabilities are P, the normalized signal is (P-a)/R.
Expectations over the records are finite weighted sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

abbrev Record := Option Bool

/-- Site probabilities with observation rate p and conditional success probability q. -/
def weight (p q : ℝ) : Record → ℝ
  | none => 1 - p
  | some true => p * q
  | some false => p * (1 - q)

/-- Likelihood of the signal u with respect to the reference success probability a. -/
def likelihood (a R u : ℝ) : Record → ℝ
  | none => 1
  | some true => (a + R * u) / a
  | some false => (1 - (a + R * u)) / (1 - a)

def intensity (t a : ℝ) : ℝ := t^2 / (a * (1 - a))

variable {a p q R t : ℝ}

theorem weight_nonneg (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (r : Record) :
    0 ≤ weight p q r := by
  rcases r with _ | (_ | _)
  · exact sub_nonneg.mpr hp.2
  · exact mul_nonneg hp.1 (sub_nonneg.mpr hq.2)
  · exact mul_nonneg hp.1 hq.1

theorem sum_weight (p q : ℝ) : ∑ r, weight p q r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [weight]
  ring

theorem likelihood_nonneg (ha : a ∈ Set.Ioo 0 1) {u : ℝ} (hu : a + R * u ∈ Set.Icc 0 1)
    (r : Record) : 0 ≤ likelihood a R u r := by
  rcases r with _ | (_ | _)
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ha.2.le)
  · exact div_nonneg hu.1 ha.1.le

theorem weight_mul_likelihood (ha : a ∈ Set.Ioo 0 1) (p R u : ℝ) (r : Record) :
    weight p a r * likelihood a R u r = weight p (a + R * u) r := by
  have h₀ := ha.1.ne'
  have h₁ := (sub_pos.mpr ha.2).ne'
  rcases r with _ | (_ | _) <;> simp only [weight,likelihood] <;> field_simp

theorem sum_likelihood_mul_likelihood (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (t u v : ℝ) :
    (∑ r, weight (t^2 / R^2) a r * likelihood a R u r * likelihood a R v r) =
      1 + intensity t a * (u * v) := by
  have h₀ := ha.1.ne'
  have h₁ := (sub_pos.mpr ha.2).ne'
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [weight, likelihood, intensity]
  field_simp
  ring

variable {I : Type*}

def signal (a R : ℝ) (P : I → ℝ) (i : I) : ℝ := (P i - a) / R

theorem signal_recover (hR : 0 < R) (a : ℝ) (P : I → ℝ) (i : I) :
    a + R * signal a R P i = P i := by
  rw [signal, mul_div_cancel₀ _ hR.ne', add_sub_cancel]

theorem abs_signal_le (ha : a ∈ Set.Icc 0 1) (hR : 0 < R) {P : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (i : I) : |signal a R P i| ≤ R⁻¹ := by
  rw [signal, abs_div, abs_of_pos hR, ← one_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;>
    linarith only [ha.1,ha.2,(hP i).1,(hP i).2])) hR.le

variable [Fintype I]

def recordWeight (p : ℝ) (P : I → ℝ) (ω : I → Record) : ℝ :=
  ∏ i, weight p (P i) (ω i)

def density (a R : ℝ) (u : I → ℝ) (ω : I → Record) : ℝ :=
  ∏ i, likelihood a R (u i) (ω i)

theorem recordWeight_nonneg (hp : p ∈ Set.Icc 0 1) {P : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (ω : I → Record) : 0 ≤ recordWeight p P ω :=
  Finset.prod_nonneg fun i _ => weight_nonneg hp (hP i) (ω i)

theorem density_nonneg (ha : a ∈ Set.Ioo 0 1) {u : I → ℝ}
    (hu : ∀ i, a + R * u i ∈ Set.Icc 0 1) (ω : I → Record) : 0 ≤ density a R u ω :=
  Finset.prod_nonneg fun i _ => likelihood_nonneg ha (hu i) (ω i)

theorem recordWeight_mul_density (ha : a ∈ Set.Ioo 0 1) (p R : ℝ)
    (u : I → ℝ) (ω : I → Record) :
    recordWeight p (fun _ => a) ω * density a R u ω =
      recordWeight p (fun i => a + R * u i) ω := by
  simp only [recordWeight, density, ← Finset.prod_mul_distrib, weight_mul_likelihood ha]

theorem recordWeight_mul_density_signal (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (p : ℝ) (P : I → ℝ) (ω : I → Record) :
    recordWeight p (fun _ => a) ω * density a R (signal a R P) ω = recordWeight p P ω := by
  rw [recordWeight_mul_density ha, funext (signal_recover hR a P)]

variable [DecidableEq I]

theorem sum_recordWeight (p : ℝ) (P : I → ℝ) : ∑ ω, recordWeight p P ω = 1 := by
  simpa only [recordWeight, sum_weight, Finset.prod_const_one] using
    (Fintype.prod_sum (fun i r => weight p (P i) r)).symm

theorem sum_density (ha : a ∈ Set.Ioo 0 1) (p R : ℝ) (u : I → ℝ) :
    ∑ ω, recordWeight p (fun _ => a) ω * density a R u ω = 1 := by
  simp only [recordWeight_mul_density ha, sum_recordWeight]

/-- Exact replica overlap for the three possible records at each site. -/
theorem sum_density_mul_density (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (t : ℝ) (u v : I → ℝ) :
    (∑ ω, recordWeight (t^2 / R^2) (fun _ => a) ω * density a R u ω * density a R v ω) =
      ∏ i, (1 + intensity t a * (u i * v i)) := by
  have he := (Fintype.prod_sum (fun i r => weight (t^2 / R^2) a r * likelihood a R (u i) r *
    likelihood a R (v i) r)).symm
  simp only [Finset.prod_mul_distrib] at he
  exact he.trans (Finset.prod_congr rfl fun i _ => sum_likelihood_mul_likelihood ha hR t _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
