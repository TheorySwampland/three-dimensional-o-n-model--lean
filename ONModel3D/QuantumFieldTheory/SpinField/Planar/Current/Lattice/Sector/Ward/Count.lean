module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Profile

/-!
# Sums over the faces of the box

A face is divided into dyadic shells. The number of sites of a shell is at
most nine times the square of its outer radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Finset (Icc)

theorem abs_le_floor {A : ℝ} {t : ℤ} (h : |(t : ℝ)| ≤ A) :
    t ∈ Icc (-(⌊A⌋₊ : ℤ)) ⌊A⌋₊ := by
  have h₁ : ((t.natAbs : ℕ) : ℝ) ≤ A := by rwa [Nat.cast_natAbs, Int.cast_abs]
  have h₂ : t.natAbs ≤ ⌊A⌋₊ := Nat.le_floor h₁
  rw [Finset.mem_Icc]
  omega

theorem mem_abs {l : ℕ} {t : ℤ} (h : t ∈ Icc (-(l : ℤ)) l) : |(t : ℝ)| ≤ l := by
  rw [Finset.mem_Icc] at h
  exact abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem card_line (n : ℕ) : ((Icc (-(n : ℤ)) n).card : ℝ) = 2 * n + 1 := by
  rw [Int.card_Icc]
  have : ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 := by omega
  rw [this]
  push_cast
  ring

theorem card_square {A : ℝ} (hA : 1 ≤ A) {s : Finset (ℤ × ℤ)}
    (hs : ∀ q ∈ s, |(q.1 : ℝ)| ≤ A ∧ |(q.2 : ℝ)| ≤ A) : (s.card : ℝ) ≤ 9 * A ^ 2 := by
  let n := ⌊A⌋₊
  have hn : (n : ℝ) ≤ A := Nat.floor_le (by linarith)
  have hsub : s ⊆ Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n := fun q hq =>
    Finset.mem_product.mpr ⟨abs_le_floor (hs q hq).1, abs_le_floor (hs q hq).2⟩
  have hc : (s.card : ℝ) ≤ (2 * n + 1) ^ 2 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_eq ?_
    rw [Finset.card_product, Nat.cast_mul, card_line, sq]
  have h₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The dyadic shell with outer radius A. -/
def InShell (A : ℝ) (k : ℕ) (q : ℤ × ℤ) : Prop :=
  |(q.1 : ℝ)| ≤ A ∧ |(q.2 : ℝ)| ≤ A ∧ (k = 0 ∨ A ≤ 2 * max |(q.1 : ℝ)| |(q.2 : ℝ)|)

theorem exists_shell {X : ℝ} {N : ℕ} {q : ℤ × ℤ} (h₁ : |(q.1 : ℝ)| ≤ 2 ^ N * X)
    (h₂ : |(q.2 : ℝ)| ≤ 2 ^ N * X) : ∃ k ≤ N, InShell (2 ^ k * X) k q := by
  classical
  let P (k : ℕ) : Prop := max |(q.1 : ℝ)| |(q.2 : ℝ)| ≤ 2 ^ k * X
  have hP : ∃ k, P k := ⟨N, max_le h₁ h₂⟩
  refine ⟨Nat.find hP, Nat.find_min' hP (max_le h₁ h₂), ?_⟩
  have hs := Nat.find_spec hP
  refine ⟨(le_max_left _ _).trans hs, (le_max_right _ _).trans hs, ?_⟩
  by_cases h0 : Nat.find hP = 0
  · exact .inl h0
  · right
    have hm := Nat.find_min hP (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
    have hm' := (not_le.mp hm).le
    have hk : (2 : ℝ) ^ Nat.find hP = 2 * 2 ^ (Nat.find hP - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    rw [hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm' zero_le_two

/-- The far face, shell by shell. -/
theorem shell_sum {X : ℝ} (hX : 1 ≤ X) {N l : ℕ} (hl : (l : ℝ) ≤ 2 ^ N * X) {f : ℤ → ℤ → ℝ}
    {c : ℕ → ℝ} (hc : ∀ k ≤ N, 0 ≤ c k)
    (hf : ∀ k ≤ N, ∀ t ∈ Icc (-(l : ℤ)) l, ∀ u ∈ Icc (-(l : ℤ)) l,
      InShell (2 ^ k * X) k (t, u) → f t u ≤ c k) :
    ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l, f t u ≤
      ∑ k ∈ Finset.range (N + 1), 9 * (2 ^ k * X) ^ 2 * c k := by
  classical
  let I := Icc (-(l : ℤ)) l
  rw [← Finset.sum_product' I I f]
  have hq (q : ℤ × ℤ) (hq : q ∈ I ×ˢ I) : f q.1 q.2 ≤
      ∑ k ∈ Finset.range (N + 1), if InShell (2 ^ k * X) k q then c k else 0 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hq
    obtain ⟨k, hk, hs⟩ := exists_shell ((mem_abs h₁).trans hl) ((mem_abs h₂).trans hl)
    refine (hf k hk q.1 h₁ q.2 h₂ hs).trans ?_
    have hh := Finset.single_le_sum (f := fun k => if InShell (2 ^ k * X) k q then c k else 0)
      (s := Finset.range (N + 1)) (fun k hk => by
        split
        · exact hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        · exact le_rfl) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
    rwa [ite_eq_left hs] at hh
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ 2 ^ k * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hX
  exact mul_le_mul_of_nonneg_right (card_square h1 fun q hq =>
    ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
      (hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- The face on the mirror. -/
theorem flat_sum {A c : ℝ} (hA : 1 ≤ A) {l : ℕ} (hl : (l : ℝ) ≤ A) (hc : 0 ≤ c) {f : ℤ → ℤ → ℝ}
    (hf : ∀ t ∈ Icc (-(l : ℤ)) l, ∀ u ∈ Icc (-(l : ℤ)) l, f t u ≤ c) :
    ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l, f t u ≤ 9 * A ^ 2 * c := by
  rw [← Finset.sum_product' _ _ f]
  refine (Finset.sum_le_card_nsmul _ _ c fun q hq => hf q.1 (Finset.mem_product.mp hq).1 q.2
    (Finset.mem_product.mp hq).2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_square hA fun q hq =>
    ⟨(mem_abs (Finset.mem_product.mp hq).1).trans hl,
      (mem_abs (Finset.mem_product.mp hq).2).trans hl⟩) hc

/-- One side face. -/
theorem side_sum {X A c : ℝ} (hX : 1 ≤ X) (hA : 1 ≤ A) {L l : ℕ} (hL : (L : ℝ) ≤ X)
    (hl : (l : ℝ) ≤ A) (hc : 0 ≤ c) {f : ℤ → ℤ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℤ) L, ∀ u ∈ Icc (-(l : ℤ)) l, f s u ≤ c) :
    ∑ s ∈ Icc (0 : ℤ) L, ∑ u ∈ Icc (-(l : ℤ)) l, f s u ≤ 6 * (X * A) * c := by
  rw [← Finset.sum_product' _ _ f]
  refine (Finset.sum_le_card_nsmul _ _ c fun q hq => hf q.1 (Finset.mem_product.mp hq).1 q.2
    (Finset.mem_product.mp hq).2).trans ?_
  rw [nsmul_eq_mul, Finset.card_product, Nat.cast_mul, card_line, Int.card_Icc]
  have h₁ : ((L : ℤ) + 1 - 0).toNat = L + 1 := by omega
  rw [h₁]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h₂ : (L : ℝ) + 1 ≤ 2 * X := by linarith
  have h₃ : 2 * (l : ℝ) + 1 ≤ 3 * A := by linarith
  calc
    _ ≤ 2 * X * (3 * A) := mul_le_mul h₂ h₃ (by positivity) (by linarith)
    _ = _ := by ring

/-- The absolute value of the sum over all faces. -/
theorem faces_abs {L l : ℕ} (V : Fin 3 → ℤ → ℤ → ℤ → ℝ) :
    |∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l, (V 0 L t u - V 0 0 t u) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ u ∈ Icc (-(l : ℤ)) l,
        (V 1 s l u - V 1 s (-(l : ℤ) - 1) u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ t ∈ Icc (-(l : ℤ)) l,
        (V 2 s t l - V 2 s t (-(l : ℤ) - 1)))| ≤
      (∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l, |V 0 L t u| +
        ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l, |V 0 0 t u|) +
      (∑ s ∈ Icc (0 : ℤ) L, ∑ u ∈ Icc (-(l : ℤ)) l, |V 1 s l u| +
        ∑ s ∈ Icc (0 : ℤ) L, ∑ u ∈ Icc (-(l : ℤ)) l, |V 1 s (-(l : ℤ) - 1) u|) +
      (∑ s ∈ Icc (0 : ℤ) L, ∑ t ∈ Icc (-(l : ℤ)) l, |V 2 s t l| +
        ∑ s ∈ Icc (0 : ℤ) L, ∑ t ∈ Icc (-(l : ℤ)) l, |V 2 s t (-(l : ℤ) - 1)|) := by
  have h₀ (S T : Finset ℤ) (f g : ℤ → ℤ → ℝ) :
      ∑ s ∈ S, ∑ t ∈ T, |f s t - g s t| ≤
        ∑ s ∈ S, ∑ t ∈ T, |f s t| + ∑ s ∈ S, ∑ t ∈ T, |g s t| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => abs_sub _ _
  have h₁ (S T : Finset ℤ) (f g : ℤ → ℤ → ℝ) :
      |∑ s ∈ S, ramp L s * ∑ t ∈ T, (f s t - g s t)| ≤
        ∑ s ∈ S, ∑ t ∈ T, |f s t| + ∑ s ∈ S, ∑ t ∈ T, |g s t| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => ?_).trans
      (h₀ S T f g))
    obtain ⟨r₀, r₁⟩ := ramp_bounds L s
    rw [abs_mul, abs_of_nonneg r₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) r₁).trans (Finset.abs_sum_le_sum_abs _ _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ =>
      Finset.abs_sum_le_sum_abs _ _).trans (h₀ _ _ _ _))
  · exact h₁ _ _ (fun s u => V 1 s l u) fun s u => V 1 s (-(l : ℤ) - 1) u
  · exact h₁ _ _ (fun s t => V 2 s t l) fun s t => V 2 s t (-(l : ℤ) - 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
