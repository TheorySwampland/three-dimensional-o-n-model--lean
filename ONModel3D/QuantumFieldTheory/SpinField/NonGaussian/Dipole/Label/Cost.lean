module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Local

/-! Count double centers and ordinary ends separately. The exchange
preserves the total number of double centers and adds exactly two
ordinary ends for every auxiliary dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r m n : ℕ} {C K : ℝ}
  {X Y U V : List Site} {P N R S : List Slot}

def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (s m n : ℕ) : ℝ :=
  Real.sqrt (harmonic ν s) ^ m * Real.sqrt (magnetic ν s) ^ n

theorem cost_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (s m n : ℕ) :
    0 ≤ cost ν s m n := by unfold cost; positivity

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (C : ℝ)
    (X Y : List Site) (P N : List Slot) : Prop :=
  value ν s X Y P N ≤ C * cost ν s (X.length+Y.length) (P.length+N.length)

theorem Bound.mono (h : Bound ν s C X Y P N) (hc : C ≤ K) : Bound ν s K X Y P N :=
  LE.le.trans h (mul_le_mul_of_nonneg_right hc (cost_nonneg _ _ _ _))

theorem Bound.flip (h : Bound ν s C X Y P N) : Bound ν s C Y X N P := by
  unfold Bound
  rw [value_flip, Nat.add_comm Y.length, Nat.add_comm N.length]
  exact h

theorem Bound.product (hν : IsFreeBoundaryState β ν) {j : ℕ}
    (h : Bound ν s C X Y P N) (g : Bound ν s C U V R S)
    (hm : X.length + Y.length + (U.length + V.length) = m)
    (hn : P.length + N.length + (R.length + S.length) = n + 2*j) :
    value ν s X Y P N * value ν s U V R S ≤
      C^2 * cost ν s m n * magnetic ν s ^ j := by
  unfold Bound at h g
  refine (mul_le_mul h g (value_nonneg hν _ _ _ _ _)
    ((value_nonneg hν _ _ _ _ _).trans h)).trans_eq ?_
  have he : cost ν s m n * magnetic ν s ^ j = cost ν s m (n + 2*j) := by
    unfold cost
    rw [pow_add, pow_mul, Real.sq_sqrt (magnetic_pos hν _).le, mul_assoc]
  rw [mul_assoc (C^2), he, ← hn, ← hm]
  simp only [cost,pow_add]
  ring

/-- The separation and total-charge conditions of the induction. -/
structure Admissible (r : ℕ) (X Y : List Site) (P N : List Slot) : Prop where
  layout : Layout r (X++Y) P N
  balance : 2*X.length + P.length = 2*Y.length + N.length

theorem Admissible.flip (h : Admissible r X Y P N) : Admissible r Y X N P :=
  ⟨h.layout.flip.perm List.perm_append_comm,h.balance.symm⟩

def Level (ν : ProbabilityMeasure (SpinConfiguration 2)) (s r m n : ℕ) (C : ℝ) : Prop :=
  ∀ (X Y : List Site) (P N : List Slot), X.length + Y.length ≤ m →
    P.length + N.length ≤ n → Admissible r X Y P N → Bound ν s C X Y P N

theorem Level.mono (h : Level ν s r m n C) (hk : C ≤ K) : Level ν s r m n K :=
  fun X Y P N hd ho hv => (h X Y P N hd ho hv).mono hk

theorem base_level (hν : IsFreeBoundaryState β ν) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ r : ℕ, s ≤ r → Level ν s r 0 n C := by
  obtain ⟨B,hB,h⟩ := ordinary_bound hν
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hp := Nat.factorial_pos n
  refine ⟨n.factorial * B^n, by positivity, fun s hs r hr X Y P N hm hn hv => ?_⟩
  have hbal := hv.balance
  obtain rfl : X = [] := List.length_eq_zero_iff.mp (by omega)
  obtain rfl : Y = [] := List.length_eq_zero_iff.mp (by omega)
  have he : N.length = P.length := by simpa using hbal.symm
  have hk : P.length ≤ n := by omega
  have hu := h s hs P N (hv.layout.ordinary.mono hr) he.symm
  unfold Bound value cost
  rw [doubles_nil, he, ← two_mul P.length, pow_mul, Real.sq_sqrt (magnetic_pos hν _).le]
  simp only [List.length_nil, Nat.add_zero, pow_zero, one_mul]
  rw [mul_pow, ← mul_assoc] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hk)) (pow_le_pow_right₀ hB hk)
      (by positivity) (by positivity)) (pow_nonneg (magnetic_pos hν s).le _))

structure Terminal (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (C : ℝ) : Prop where
  single : ∀ (x : Site) (b : Slot), Apart s (.fixed x) b →
    Bound ν s C [x] [] [] [b,.window x]
  pair : ∀ x y, Far (2*s) x y → Bound ν s C [x] [y] [.window y] [.window x]

theorem Terminal.mono (h : Terminal ν s C) (hk : C ≤ K) : Terminal ν s K :=
  ⟨fun x b hb => (h.single x b hb).mono hk,fun x y hy => (h.pair x y hy).mono hk⟩

theorem terminal_bound (hν : IsFreeBoundaryState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → Terminal ν s C := by
  obtain ⟨A,hA,ha⟩ := single_bound hν
  obtain ⟨B,_,hb⟩ := double_bound hν
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun s hs => ⟨?_,?_⟩⟩
  · intro x b hx
    apply Bound.mono (C := A) _ (le_max_left _ _)
    change _ ≤ A * (Real.sqrt (harmonic ν s) ^ 1 * Real.sqrt (magnetic ν s) ^ 2)
    rw [pow_one,Real.sq_sqrt (magnetic_pos hν _).le]
    exact (ha s hs x b hx).trans_eq (by ring)
  · intro x y hx
    apply Bound.mono (C := B) _ (le_max_right _ _)
    change _ ≤ B * (Real.sqrt (harmonic ν s) ^ 2 * Real.sqrt (magnetic ν s) ^ 2)
    rw [Real.sq_sqrt (harmonic_pos hν _).le, Real.sq_sqrt (magnetic_pos hν _).le]
    exact (hb s hs x y hx).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
end
