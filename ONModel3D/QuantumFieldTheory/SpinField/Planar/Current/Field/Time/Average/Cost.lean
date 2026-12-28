module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Piece
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum over a nonempty closed row gains a small factor from
its first component. A pair of ordinary endpoints either shares a
vacuum path or leaves two distinct paths to the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {G : List V → Prop} {m k i j : ℕ}
    {D : Finset Site} {P : Site → V} {z y : V} {f W M θ : ℝ}

def saving (θ : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else θ

theorem saving_pos (hθ : 0 ≤ θ) (k : ℕ) : 0 ≤ saving θ k := by
  unfold saving
  split <;> first | exact zero_le_one | exact hθ

theorem saving_le (hθ : θ ≤ 1) (k : ℕ) : saving θ k ≤ 1 := by
  unfold saving
  split <;> first | exact le_rfl | exact hθ

theorem saving_mul (hθ : 0 ≤ θ) (ht : θ ≤ 1) (hk : 0 < i+j) :
    saving θ i * saving θ j ≤ θ := by
  by_cases hi : i = 0
  · simp [saving,hi,show j ≠ 0 by omega]
  rw [saving,ite_eq_right hi]
  exact mul_le_of_le_one_right hθ (saving_le ht j)

def rate (m : ℕ) := factor m * count m * 2

def single (m : ℕ) := factor m * count m * rate m ^ m

def double (m : ℕ) :=
  factor m * count m * ((m.factorial : ℝ) * rate m ^ m + single m)

theorem rate_ge (m : ℕ) : 1 ≤ rate m :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (factor_ge m) (count_ge m)) (by norm_num)

theorem single_ge (m : ℕ) : 1 ≤ single m :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (factor_ge m) (count_ge m))
    (one_le_pow₀ (rate_ge m))

theorem double_ge (m : ℕ) : 1 ≤ double m := by
  have ht := zero_le_one.trans (rate_ge m)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (factor_ge m) (count_ge m))
    (le_add_of_nonneg_of_le (by positivity) (single_ge m))

private theorem multiply {a b c : ℝ} (hM : 0 ≤ M) (he : i+j = k) (h : a*b ≤ c) :
    a*M^i * (b*M^j) ≤ c*M^k := by
  rw [mul_mul_mul_comm,← pow_add,he]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hM _)

structure Closed (D : Finset Site) (P : Site → V) (R : Rotor V E) (G : List V → Prop)
    (m : ℕ) (θ M : ℝ) : Prop where
  hereditary : Hereditary G
  small : 0 ≤ θ
  unit : θ ≤ 1
  nonneg : 0 ≤ M
  pieces : ∀ k, 0 < k → k ≤ m → Packed D P k (Piece R G []) (2 * θ * M^k)

def Open (D : Finset Site) (P : Site → V) (R : Rotor V E) (G : List V → Prop)
    (m : ℕ) (f M : ℝ) (y : V) : Prop :=
  ∀ k ≤ m, Packed D P k (Piece R G [y]) (f * M^k)

theorem Closed.cost (h : Closed D P R G m θ M) (hk : k ≤ m) :
    Packed D P k (Row R G []) (rate m ^ k * saving θ k * M^k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k.eq_zero_or_pos with hk₀|hk₀
    · subst k
      have ht : Packed D P 0 (Row R G []) ((D.card:ℝ)^0 * 1) := by
        refine Packed.const zero_le_one ?_
        intro L c hl hr
        obtain rfl := List.length_eq_zero_iff.mp hl
        exact hr.empty.le
      simpa [saving] using ht
    have hM := h.nonneg
    have ht := h.small
    have hr := zero_le_one.trans (rate_ge m)
    have hs : Packed D P k (Fork 1 (Piece R G []) (Row R G []))
        (count m * (2 * θ * rate m^(k-1) * M^k)) := by
      refine Packed.split hk (by positivity) ?_
      intro i j hi he
      refine ⟨_,_,h.pieces i hi (by omega),ih j (by omega) (by omega),multiply hM he ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_of_le_one_right (pow_nonneg hr _) (saving_le h.unit j)).trans
        (pow_le_pow_right₀ (rate_ge m) (by omega))
    refine (hs.mul (zero_le_one.trans (factor_ge m)) ?_).mono ?_
    · intro L c hl ht
      exact ht.closed h.hereditary (hl.le.trans hk) (hl.symm ▸ hk₀)
    rw [saving,ite_eq_right hk₀.ne',show rate m ^ k = rate m ^ (k-1) * rate m by
      rw [← pow_succ,Nat.sub_add_cancel hk₀]]
    unfold rate
    exact le_of_eq (by ring)

theorem Closed.single_cost (h : Closed D P R G m θ M) (hf : 0 ≤ f)
    (hy : Open D P R G m f M y) (hk : k ≤ m) :
    Packed D P k (Row R G [y]) (single m * f * M^k) := by
  have hM := h.nonneg
  have hr := zero_le_one.trans (rate_ge m)
  have hs : Packed D P k (Fork 0 (Piece R G [y]) (Row R G []))
      (count m * (f * rate m^m * M^k)) := by
    refine Packed.split hk (by positivity) ?_
    intro i j _ he
    refine ⟨_,_,hy i (by omega),h.cost (k := j) (by omega),multiply hM he ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hf
    exact (mul_le_of_le_one_right (pow_nonneg hr _) (saving_le h.unit j)).trans
      (pow_le_pow_right₀ (rate_ge m) (by omega))
  refine (hs.mul (zero_le_one.trans (factor_ge m)) ?_).mono ?_
  · intro L c hl ht
    exact ht.one h.hereditary (hl.le.trans hk)
  unfold single
  exact le_of_eq (by ring)

theorem Closed.double_cost (h : Closed D P R G m θ M) (hf : 0 ≤ f)
    (hy : Open D P R G m f M y) (hz : Open D P R G m f M z)
    (hw : 0 ≤ W) (hs : f^2 ≤ θ * W)
    (hv : ∀ i ≤ m, (∑ x : Fin i → ↥D, path R y z (marks P x)) ≤ W * saving θ i * M^i)
    (hk₀ : 0 < k) (hk : k ≤ m) :
    Packed D P k (Row R G [y,z]) (double m * θ * W * M^k) := by
  have hM := h.nonneg
  have ht := h.small
  have hr := zero_le_one.trans (rate_ge m)
  have hu := zero_le_one.trans (single_ge m)
  have hd : Packed D P k (Fork 0 (Piece R G [y,z]) (Row R G []))
      (count m * ((m.factorial:ℝ) * rate m^m * W * θ * M^k)) := by
    refine Packed.split hk (by positivity) ?_
    intro i j _ he
    have hi : i ≤ m := by omega
    have hj : j ≤ m := by omega
    have hp := Piece.two (G := G) (hv i hi)
    rw [← mul_assoc] at hp
    refine ⟨_,_,hp,h.cost hj,multiply hM he ?_⟩
    have h₁ := saving_pos ht i
    have h₂ := saving_pos ht j
    calc
      _ = ((i.factorial:ℝ) * rate m^j * W) * (saving θ i * saving θ j) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
          (pow_le_pow_right₀ (rate_ge m) hj) (by positivity) (by positivity)) hw)
        (saving_mul ht h.unit (by omega)) (by positivity) (by positivity)
  have hs' : Packed D P k (Fork 0 (Piece R G [y]) (Row R G [z]))
      (count m * (single m * (θ * W) * M^k)) := by
    refine Packed.split hk (by positivity) ?_
    intro i j _ he
    refine ⟨_,_,hy i (by omega),h.single_cost hf hz (k := j) (by omega),multiply hM he ?_⟩
    rw [mul_left_comm f,← sq]
    exact mul_le_mul_of_nonneg_left hs hu
  refine ((hd.or hs').mul (zero_le_one.trans (factor_ge m)) ?_).mono ?_
  · intro L c hl ht
    exact ht.two h.hereditary (hl.le.trans hk)
  unfold double
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
