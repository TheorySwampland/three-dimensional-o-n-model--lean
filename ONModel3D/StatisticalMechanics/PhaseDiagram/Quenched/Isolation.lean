module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marks

/-! A nonempty mark which fails isolation has a nonempty neighbor.
The cost of deleting such marks is controlled by counting ordered pairs
and using the two-site marginal of the independent marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

def nonemptyMark (i : Option (Fin 3)) : ℝ := if i = none then 0 else 1

theorem nonemptyMark_nonneg (i : Option (Fin 3)) : 0 ≤ nonemptyMark i := by
  cases i <;> simp [nonemptyMark]

theorem sum_chance_nonemptyMark (s : ℝ) (c : Fin 3 → ℝ) :
    (∑ i, chance s c i * nonemptyMark i) = s * ∑ i, c i := by
  rw [Fintype.sum_option]
  simp [chance, nonemptyMark, Finset.mul_sum]

variable {T : Type}

def Isolated (D : T → Finset T) (ω : T → Option (Fin 3)) (a : T) : Prop :=
  ω a ≠ none ∧ ∀ b ∈ D a, ω b = none

theorem Isolated.not_mem {D : T → Finset T} {ω : T → Option (Fin 3)} {a b : T}
    (ha : Isolated D ω a) (hb : Isolated D ω b) : b ∉ D a :=
  fun h => hb.1 (ha.2 b h)

open scoped Classical

def nonisolatedMark (D : T → Finset T) (ω : T → Option (Fin 3)) (a : T) : ℝ :=
  if Isolated D ω a then 0 else nonemptyMark (ω a)

theorem nonisolatedMark_eq (D : T → Finset T) (ω : T → Option (Fin 3)) (a : T) :
    nonisolatedMark D ω a = if ω a ≠ none ∧ ¬ Isolated D ω a then 1 else 0 := by
  by_cases hi : Isolated D ω a
  · simp [nonisolatedMark, hi]
  by_cases ha : ω a = none <;> simp [nonisolatedMark, hi, nonemptyMark, ha]

theorem nonisolatedMark_le (D : T → Finset T) (ω : T → Option (Fin 3)) (a : T) :
    nonisolatedMark D ω a ≤ ∑ b ∈ D a, nonemptyMark (ω a) * nonemptyMark (ω b) := by
  have hn (b : T) (_ : b ∈ D a) : 0 ≤ nonemptyMark (ω a) * nonemptyMark (ω b) :=
    mul_nonneg (nonemptyMark_nonneg _) (nonemptyMark_nonneg _)
  rw [nonisolatedMark_eq]
  split
  · rename_i h
    have hex : ∃ b ∈ D a, ω b ≠ none := by
      by_contra! he
      exact h.2 ⟨h.1, he⟩
    obtain ⟨b, hb, hω⟩ := hex
    refine le_trans ?_ (Finset.single_le_sum hn hb)
    simp [nonemptyMark, h.1, hω]
  · exact Finset.sum_nonneg hn

variable [Fintype T]

theorem sum_mass_nonemptyMark (s : ℝ) (c : Fin 3 → ℝ) (a : T) :
    (∑ ω, mass s c ω * nonemptyMark (ω a)) = s * ∑ i, c i := by
  rw [sum_mass_eval, sum_chance_nonemptyMark]

theorem sum_mass_pair_nonemptyMark (s : ℝ) (c : Fin 3 → ℝ) {a b : T} (hab : a ≠ b) :
    (∑ ω, mass s c ω * (nonemptyMark (ω a) * nonemptyMark (ω b))) = (s * ∑ i, c i)^2 := by
  rw [sum_mass_pair s c hab nonemptyMark nonemptyMark, sum_chance_nonemptyMark, sq]

variable {s : ℝ} {c : Fin 3 → ℝ}

theorem sum_mass_nonisolated_le (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (D : T → Finset T) (hd : ∀ a, a ∉ D a) (a : T) :
    (∑ ω, mass s c ω * nonisolatedMark D ω a) ≤ (D a).card * (s * ∑ i, c i)^2 := by
  refine le_trans (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (nonisolatedMark_le D ω a) (mass_nonneg hs hc hle ω)) ?_
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _b ∈ D a, (s * ∑ i, c i)^2 := by
      refine Finset.sum_congr rfl fun b hb => sum_mass_pair_nonemptyMark s c ?_
      exact fun h => hd a (h.symm ▸ hb)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem sum_mass_sum_nonisolated_le (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (D : T → Finset T) (hd : ∀ a, a ∉ D a) (S : Finset T) :
    (∑ ω, mass s c ω * ∑ a ∈ S, nonisolatedMark D ω a) ≤
      ∑ a ∈ S, (D a).card * (s * ∑ i, c i)^2 := by
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => sum_mass_nonisolated_le hs hc hle D hd a

theorem sum_mass_sum_nonisolated_le_of_card (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (D : T → Finset T) (hd : ∀ a, a ∉ D a) (S : Finset T)
    {K : ℕ} (hK : ∀ a ∈ S, (D a).card ≤ K) :
    (∑ ω, mass s c ω * ∑ a ∈ S, nonisolatedMark D ω a) ≤
      S.card * (K * (s * ∑ i, c i)^2) := by
  refine (sum_mass_sum_nonisolated_le hs hc hle D hd S).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK a ha)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
