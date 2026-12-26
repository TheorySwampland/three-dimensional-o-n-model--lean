module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Band
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Sign
import Mathlib.Tactic

/-! Realize an Ising field as edges to a common ghost vertex. Gauge
fixing its sign gives the original numerator with a factor of two. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Finset ConstructiveQFT.Model.Ising3D.ScalingLimit
open FiniteSpin
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (signCharge)
open QuantumFieldTheory.SpinField.Critical.AxialComparison (sign_bond sign_single)

variable {V E : Type}

def gauge (V : Type) : (Bool × (V → Bool)) ≃ (Option V → Bool) where
  toFun p i := i.elim p.1 fun k => p.2 k == p.1
  invFun σ := (σ none, fun i => σ (some i) == σ none)
  left_inv p := by
    rcases p with ⟨b, σ⟩
    refine Prod.ext rfl (funext fun i => ?_)
    change ((σ i == b) == b) = σ i
    cases b <;> cases σ i <;> rfl
  right_inv σ := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change ((σ (some i) == σ none) == σ none) = σ (some i)
      cases σ (some i) <;> cases σ none <;> rfl

theorem gauge_some (b : Bool) (σ : V → Bool) (i : V) :
    sign (gauge V (b, σ) (some i)) = sign (σ i) * sign b := by
  change sign (σ i == b) = _
  cases σ i <;> cases b <;> norm_num [sign]

theorem gauge_none (b : Bool) (σ : V → Bool) :
    sign (gauge V (b, σ) none) = sign b := rfl

variable (u v : E → V) {A : E ⊕ V → ℝ} (hA : 0 ≤ A)

def ghost : RandomCurrent.Graph (Option V) (E ⊕ V) where
  left := Sum.elim (some ∘ u) some
  right := Sum.elim (some ∘ v) (fun _ => none)
  coupling := A
  nonneg := hA

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype E] in
private theorem gauge_edge (e : E ⊕ V) (b : Bool) (σ : V → Bool) :
    monomial (edgeExponents (ghost u v hA).left (ghost u v hA).right e) (gauge V (b, σ)) =
      monomial (signCharge u v e) σ := by
  rw [edgeExponents, monomial_add, sign_single, sign_single]
  cases e with
  | inl e =>
    change sign (gauge V (b, σ) (some (u e))) * sign (gauge V (b, σ) (some (v e))) =
      monomial (QuantumFieldTheory.SpinField.Critical.AxialComparison.bondPower u v e) σ
    rw [gauge_some, gauge_some, sign_bond, mul_mul_mul_comm]
    cases b <;> simp [sign]
  | inr i =>
    change sign (gauge V (b, σ) (some i)) * sign (gauge V (b, σ) none) =
      monomial (Pi.single i 1) σ
    rw [gauge_some, gauge_none, sign_single]
    cases b <;> simp [sign]

private theorem ghost_num (P : Option V → ℕ) (p : V → ℕ)
    (h : ∀ b σ, monomial P (gauge V (b, σ)) = monomial p σ) :
    numerator univ (edgeExponents (ghost u v hA).left (ghost u v hA).right) A P =
      2 * numerator univ (signCharge u v) A p := by
  have he (b : Bool) (σ : V → Bool) :
      boltzmann univ (edgeExponents (ghost u v hA).left (ghost u v hA).right) A (gauge V (b, σ)) =
        boltzmann univ (signCharge u v) A σ := by simp only [boltzmann, gauge_edge]
  unfold numerator
  rw [← Equiv.sum_comp (gauge V), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [he, h, two_mul]

variable [DecidableEq E]

theorem ghost_corr (i k : Option V) (p : V → ℕ)
    (h : ∀ b σ, sign (gauge V (b, σ) i) * sign (gauge V (b, σ) k) = monomial p σ) :
    two (ghost u v hA) i k = expectation univ (signCharge u v) A p := by
  have he : (ghost u v hA).edges univ = univ := by ext; simp
  rw [two, RandomCurrent.Graph.corr_eq_expectation, he, expectation]
  change numerator _ _ A _ / numerator _ _ A _ = _
  have hp (b : Bool) (σ : V → Bool) :
      monomial (Pi.single i 1 + Pi.single k 1) (gauge V (b, σ)) = monomial p σ := by
    rw [monomial_add, sign_single, sign_single, h]
  rw [ghost_num u v hA _ _ hp, ghost_num u v hA 0 0 (by simp),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

theorem ghost_one (i : V) :
    two (ghost u v hA) (some i) none =
      expectation univ (signCharge u v) A (Pi.single i 1) := by
  refine ghost_corr u v hA _ _ _ fun b σ => ?_
  rw [gauge_some, gauge_none, sign_single]
  cases b <;> simp [sign]

theorem ghost_two (i k : V) :
    two (ghost u v hA) (some i) (some k) =
      expectation univ (signCharge u v) A (Pi.single i 1 + Pi.single k 1) := by
  refine ghost_corr u v hA _ _ _ fun b σ => ?_
  rw [gauge_some, gauge_some, monomial_add, sign_single, sign_single, mul_mul_mul_comm]
  cases b <;> simp [sign]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
