module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the opening cost to the total number of legs and pieces
and to the total variation of the template weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Real

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {K L B : ℝ}

/-- One slot is charged its word length plus one, or a single unit
for one entry of an inverse template. -/
structure Charge (F : Slot) (K : ℝ) (n : ℕ) : Prop where
  positive : 1 ≤ n
  nonnegative : 0 ≤ F.cost
  weight : F.cost ≤ K ^ n

theorem magnetic_charge (t : Table) (z : ℝ) (hb : 1 ≤ B) (hk : 8*B ≤ K) :
    Charge (magnetic t z (2*B)) K (t.legs.card+1) := by
  have hn := zero_le_one.trans hb
  refine ⟨Nat.succ_pos _, by simp only [magnetic]; positivity, ?_⟩
  simp only [magnetic]
  calc
    _ ≤ 2^(t.legs.card+1) * (2*(2*B))^(t.legs.card+1) := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hk]) _

theorem inverse_charge {I : Type} (M : Template I) (i j : I)
    (hb : 0 < B) (hk : 2*B ≤ K) : Charge (M.slot B i j) K 1 :=
  ⟨le_rfl, by simp only [Template.slot]; positivity, hk.trans_eq (pow_one _).symm⟩

/-- Bound the product using only the sum of the lengths, with no
degree-dependent factor for each slot. -/
theorem Piece.charge {P : Piece} {n : P.I → ℕ} (hk : 1 ≤ K)
    (h : ∀ i ∈ P.slots, Charge (P.factor i) K (n i)) :
    P.cost ≤ (3*K) ^ ∑ i ∈ P.slots, n i := by
  have hn := zero_le_one.trans hk
  rw [← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun i hi => by
    have h₀ := (h i hi).nonnegative
    positivity) fun i hi => ?_
  have h₀ := (h i hi).weight
  have h₁ := one_le_pow₀ (n := n i) hk
  rw [mul_pow]
  refine le_trans (b := 3 * K ^ n i) (by linarith only [h₀, h₁]) ?_
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num)
    (Nat.ne_of_gt (h i hi).positive)) (by positivity)

/-- The graph count after cutting and the total variation of the signed
template integrations, sums and table weights. -/
structure Count (A : Assembly T) (K L : ℝ) : Prop where
  words : ∀ x, ∃ n : (A.piece x).I → ℕ,
    (∀ i ∈ (A.piece x).slots, Charge ((A.piece x).factor i) K (n i)) ∧
    ((∑ i ∈ (A.piece x).slots, n i) : ℕ) ≤ L
  variation : ∀ (h : A.domain) (d : ℝ), 0 ≤ d →
    (∀ x, |h.val x| ≤ d) → ‖A.collect h‖ ≤ exp L * d

theorem Count.bounded {A : Assembly T} (h : Count A K L) (hk : 1 ≤ K) (hl : 0 ≤ L) :
    A.Bounded (exp ((1 + log (3*K)) * L)) := by
  have hk' : 1 ≤ 3*K := by linarith only [hk]
  have h₀ := log_nonneg hk'
  constructor
  · intro x
    obtain ⟨n, hc, hn⟩ := h.words x
    apply (Piece.charge hk hc).trans
    rw [← Real.exp_log (zero_lt_one.trans_le hk'), ← Real.exp_natCast_mul, Real.log_exp,
      Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hn h₀).trans (by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl)
  intro f d hd hf
  refine (h.variation f d hd hf).trans (mul_le_mul_of_nonneg_right ?_ hd)
  exact Real.exp_le_exp.mpr (le_mul_of_one_le_left hl (le_add_of_nonneg_right h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
