module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Gather
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Pick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Insert

/-! The operators which insert new slots into a weighted table: the new labels of small
rank, the new labels far from all others, and the new labels with a near neighbour, whose terms
are averaged over the neighbours. See positive/insert.md, (5) and (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Finset Schatten

variable {V : Type} {b k : ℕ}

/-- The parameters of the weights: the exponent, the first order, the total height, the radius
and the height of a position. -/
structure Scale (V : Type) where
  A : ℝ
  L : ℕ
  T : ℕ
  v : ℝ
  height : V → ℕ
  A_nonneg : 0 ≤ A
  one_le : 1 ≤ L
  v_pos : 0 < v
  height_le : ∀ x, height x ≤ T

namespace Scale

variable (Λ : Scale V)

/-- The shape weight of a table. -/
def weight {n : ℕ} (z : Fin n → V) : ℝ := Shape.weight Λ.A Λ.L Λ.T (Λ.height ∘ z)

/-- The normalization of an insertion of `b` slots into `k` slots. -/
def norming (b k : ℕ) : ℝ := (Λ.v^b)⁻¹ * √((k.factorial : ℝ) / ((b+k).factorial : ℝ))

/-- The ratio of the weights of the full table and of the old slots. -/
def coef (z : Fin (b+k) → V) (S : Pick b k) : ℝ :=
  Λ.norming b k * √(Λ.weight z / Λ.weight (S.split z).2)

theorem norming_nonneg (b k : ℕ) : 0 ≤ Λ.norming b k :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg Λ.v_pos.le b)) (Real.sqrt_nonneg _)

theorem coef_nonneg (z : Fin (b+k) → V) (S : Pick b k) : 0 ≤ Λ.coef z S :=
  mul_nonneg (Λ.norming_nonneg b k) (Real.sqrt_nonneg _)

/-- The old slots as an embedding into all slots. -/
def _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Pick.old (S : Pick b k) : Fin k ↪ Fin (b+k) :=
  ⟨fun c => S.equiv (.inr c), fun _ _ h => Sum.inr_injective (S.equiv.injective h)⟩

theorem coef_le (z : Fin (b+k) → V) (S : Pick b k) : Λ.coef z S ≤ Λ.norming b k := by
  refine mul_le_of_le_one_right (Λ.norming_nonneg b k) (Real.sqrt_le_one.mpr ?_)
  exact div_le_one_of_le₀ (Shape.weight_comp (h := Λ.height ∘ z) S.old) Shape.weight_pos.le

/-- A gap of the costs gives a small coefficient. -/
theorem coef_le_exp (z : Fin (b+k) → V) (S : Pick b k) {g : ℝ}
    (h : Shape.cost Λ.A Λ.L Λ.T (Λ.height ∘ (S.split z).2) + g ≤
      Shape.cost Λ.A Λ.L Λ.T (Λ.height ∘ z)) :
    Λ.coef z S ≤ Λ.norming b k * Real.exp (-(g / (2*Λ.T))) := by
  refine mul_le_mul_of_nonneg_left ?_ (Λ.norming_nonneg b k)
  have h1 : Λ.weight z / Λ.weight (S.split z).2 ≤ Real.exp (-(g / (2*Λ.T))) ^ 2 := by
    rw [weight, weight, Shape.weight, Shape.weight, ← Real.exp_sub, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have h2 := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) Λ.T)
    rw [add_div] at h2
    have h3 : ((2:ℕ):ℝ) * -(g / (2*Λ.T)) = -(g/Λ.T) := by
      push_cast
      rw [mul_neg, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    rw [h3]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, h1⟩

/-- The product of a row bound and a column bound. -/
theorem norming_sq (b k : ℕ) {N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) :
    √(N * Λ.norming b k * ((b+k).choose b * (Λ.norming b k * D))) ≤ (Λ.v^b)⁻¹ * √(N*D) := by
  have h0 : 0 ≤ (Λ.v^b)⁻¹ := inv_nonneg.mpr (pow_nonneg Λ.v_pos.le b)
  have h1 : (Λ.norming b k)^2 * (b+k).choose b ≤ ((Λ.v^b)⁻¹)^2 := by
    rw [norming, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    have h2 : ((b+k).choose b : ℝ) * b.factorial * k.factorial = (b+k).factorial := by
      have h6 := Nat.add_choose_mul_factorial_mul_factorial b k
      rw [← Nat.choose_symm_add] at h6
      exact_mod_cast h6
    have h3 : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have h4 : (1:ℝ) ≤ b.factorial := by exact_mod_cast b.factorial_pos
    have h5 : (0:ℝ) < (b+k).choose b := by exact_mod_cast Nat.choose_pos (Nat.le_add_right b k)
    rw [← h2, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [mul_pos h3 h5]
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ = (Λ.norming b k)^2 * (b+k).choose b * (N*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg hN hD)

end Scale

variable [Fintype V] [DecidableEq V] (Λ : Scale V)

/-- The insertion of the choices with a property. -/
def simple (Λ : Scale V) (b k : ℕ) (P : (Fin (b+k) → V) → Pick b k → Prop)
    [∀ z S, Decidable (P z S)] : Matrix (Fin (b+k) → V) ((Fin b → V) × (Fin k → V)) ℝ :=
  gather (fun S : Pick b k => S.split) fun z S => if P z S then Λ.coef z S else 0

theorem top_simple_le {P : (Fin (b+k) → V) → Pick b k → Prop} [∀ z S, Decidable (P z S)]
    {m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hP : ∀ z S, P z S → (∀ i ∈ S.1, rank (Λ.height ∘ z) i < m) ∧ Λ.coef z S ≤ Λ.norming b k * D) :
    top (simple Λ b k P) ≤ (Λ.v^b)⁻¹ * √((m:ℝ)^b) * D := by
  have h0 := Λ.norming_nonneg b k
  have h1 (z : Fin (b+k) → V) (S : Pick b k) :
      |if P z S then Λ.coef z S else 0| ≤ if P z S then Λ.norming b k * D else 0 := by
    split_ifs with h
    · rw [abs_of_nonneg (Λ.coef_nonneg z S)]; exact (hP z S h).2
    · rw [abs_zero]
  refine (top_gather (r := (m:ℝ)^b * Λ.norming b k * D)
    (c := (b+k).choose b * (Λ.norming b k * D)) (by positivity) (by positivity)
    (fun z => ?_) fun w => ?_).trans ?_
  · refine (sum_le_sum fun S _ => h1 z S).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h0 hD)
    have h2 := (card_le_card (s := ({S | P z S} : Finset (Pick b k)))
      (t := ({S : Pick b k | ∀ i ∈ S.1, rank (Λ.height ∘ z) i < m} : Finset _)) fun S hS =>
        mem_filter.mpr ⟨mem_univ S, (hP z S (mem_filter.mp hS).2).1⟩).trans
          (Pick.card_low (Λ.height ∘ z) m)
    exact_mod_cast h2
  · have h3 (S : Pick b k) : |if P (S.split.symm w) S then Λ.coef (S.split.symm w) S else 0| ≤
        Λ.norming b k * D := (h1 _ S).trans (by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg h0 hD)
    refine (sum_le_sum fun S _ => h3 S).trans ?_
    rw [sum_const, card_univ, Pick.card_pick, nsmul_eq_mul]
  · have h2 := Λ.norming_sq b k (N := (m:ℝ)^b * D) (D := D) (by positivity) hD
    refine (le_of_eq (congrArg Real.sqrt ?_)).trans (h2.trans_eq ?_)
    · ring
    · rw [mul_assoc ((m:ℝ)^b), Real.sqrt_mul (by positivity), Real.sqrt_mul_self hD, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
