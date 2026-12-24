module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Layer
import Mathlib.Tactic.Ring

/-! Cyclic layered graphs. Their twisted integrals are the Hilbert–Schmidt
norms of the powers of the rotated kernel, center-plane/tilt-cost.md,
lines 49–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {B E : Type} [Fintype B] [Fintype E] (u v : E → B)


/-- The first endpoint of an edge of the cyclic graph with `n+1` layers. -/
def first (n : ℕ) : (Fin (n + 1) × E) ⊕ (Fin (n + 1) × B) → Fin (n + 1) × B :=
  Sum.elim (fun e => (e.1, u e.2)) id

def second (n : ℕ) : (Fin (n + 1) × E) ⊕ (Fin (n + 1) × B) → Fin (n + 1) × B :=
  Sum.elim (fun e => (e.1, v e.2)) fun e => (e.1 + 1, e.2)

/-- A constant rotation on the edges between layers. -/
def longitudinal {α γ : Type} (a : ℝ) : α ⊕ γ → ℝ := Sum.elim (fun _ => 0) fun _ => a

theorem total_closed (n : ℕ) (β a : ℝ) (σ : Fin (n + 1) × B → Spin N) :
    total i j (first u n) (second v n) (fun _ => β) (longitudinal a) σ =
      ∑ k, ((β * lateral u v (Function.curry σ k) : ℝ) +
        β * vertical i j a (Function.curry σ k) (Function.curry σ (k + 1))) := by
  simp only [total, Fintype.sum_sum_type, Fintype.sum_prod_type, first, second, longitudinal,
    Sum.elim_inl, Sum.elim_inr, edge_zero, Finset.sum_add_distrib, lateral, vertical,
    Function.curry, id_eq]
  push_cast
  simp only [Finset.mul_sum]

theorem prod_rotated (n : ℕ) (β a : ℝ) (x : Fin (n + 1) → B → Spin N) :
    ∏ k, rotated i j u v β a (x k, x (k + 1)) =
      Complex.exp (∑ k, ((β * lateral u v (x k) : ℝ) + β * vertical i j a (x k) (x (k + 1)))) := by
  rw [Complex.exp_sum]
  have he (k : Fin (n + 1)) : rotated i j u v β a (x k, x (k + 1)) =
      Complex.exp ((β / 2 * lateral u v (x k) : ℝ) + β * vertical i j a (x k) (x (k + 1))) *
        Complex.exp ((β / 2 * lateral u v (x (k + 1)) : ℝ)) := by
    rw [← Complex.exp_add]
    change Complex.exp _ = _
    congr 1
    push_cast
    ring
  have hs : ∏ k : Fin (n + 1), Complex.exp ((β / 2 * lateral u v (x (k + 1)) : ℝ)) =
      ∏ k, Complex.exp ((β / 2 * lateral u v (x k) : ℝ)) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1)))
      fun k => Complex.exp ((β / 2 * lateral u v (x k) : ℝ))
  simp only [he, Finset.prod_mul_distrib]
  rw [hs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twisted_closed (β a : ℝ) (J : ℕ) :
    twisted (N := N) i j (first u (2 * J + 1)) (second v (2 * J + 1)) (fun _ => β)
      (longitudinal a) = square (prior B N) (power (prior B N) (rotated i j u v β a) J) := by
  unfold twisted
  simp only [total_closed]
  rw [integral_curry (fun x : Fin (2 * J + 1 + 1) → B → Spin N => Complex.exp (∑ k,
    ((β * lateral u v (x k) : ℝ) + β * vertical i j a (x k) (x (k + 1)))))]
  simp only [← prod_rotated]
  rw [integral_cycle (hermitian_rotated i j u v β a) J, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re]

section Real

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  {ρ : Measure X} [IsProbabilityMeasure ρ] {K : C(X × X, ℝ)} {L : C(X × X, ℂ)}

theorem power_ofReal (h : ∀ p, L p = (K p : ℂ)) (n : ℕ) (p : X × X) :
    power ρ L n p = (power ρ K n p : ℂ) := by
  induction n generalizing p with
  | zero => exact h p
  | succ n ih =>
    change ∫ y, L (p.1, y) * power ρ L n (y, p.2) ∂ρ =
      ((∫ y, K (p.1, y) * power ρ K n (y, p.2) ∂ρ : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ih, h, Complex.ofReal_mul]

theorem square_ofReal (h : ∀ p, L p = (K p : ℂ)) (n : ℕ) :
    square ρ (power ρ L n) = square ρ (power ρ K n) := by
  unfold square
  simp only [power_ofReal h, Complex.norm_real]

theorem iterate_ofReal (h : ∀ p, L p = (K p : ℂ)) (n : ℕ) {g : C(X, ℂ)} {f : C(X, ℝ)}
    (hg : ∀ x, g x = (f x : ℂ)) (x : X) :
    (act ρ L)^[n] g x = ((act ρ K)^[n] f x : ℂ) := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', act_apply, act_apply,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ih, h, Complex.ofReal_mul]

end Real

theorem partition_closed (β : ℝ) (J : ℕ) :
    partition (exchange (N := N) (first u (2 * J + 1)) (second v (2 * J + 1)) fun _ => β) =
      square (prior B N) (power (prior B N) (step u v β) J) := by
  let i : Fin N := ⟨0, N.pos⟩
  have h1 := twisted_closed (N := N) (i := i) (j := i) u v β 0 J
  rw [square_ofReal (rotated_zero i i u v β)] at h1
  rw [← h1, ← twisted_zero i i]
  congr 1
  funext e
  rcases e with e | e <;> rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
