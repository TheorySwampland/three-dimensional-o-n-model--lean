module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Late
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Crowd
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Thin

/-! The cost of every reachable state is paid by a fixed fraction of the rank integral of the
positions, theorem B of research/phase-diagram/work/deficit-merge.md. In a thin layer a further
power of the thickness is left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset
open Table.Layer Table.Position

variable {ι : Type} [Fintype ι] {M L ρ ε Λ : ℝ} {J : ℕ} {mask : Fin 2 → ι → Prop} {τ : Fin 2 → ℝ}

/-- The distance of a separated label in the layer `j`. -/
def gap (M L ε : ℝ) (j : ℕ) : ℝ := M ^ 10 * M ^ j * max 1 (L / M ^ j) ^ ε

theorem upper_gap (hM : 1 < M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/10^6) (hL : 1 ≤ L) {j : ℕ}
    (hj : upper M L ε 11 j ≤ L) : upper M L ε 11 j = M * gap M L ε j ∧ M ^ j ≤ gap M L ε j ∧
      M ^ j ≤ L := by
  have hM0 : 0 < M := by linarith
  have h1 : M ^ j ≤ L := by
    by_contra hn
    push Not at hn
    have h2 : (L / M ^ j) ^ (1:ℝ) ≤ (L / M ^ j) ^ ε :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one (by positivity)).2 hn.le)
        (hε1.trans (by norm_num))
    rw [Real.rpow_one] at h2
    have h3 : M ^ 11 * L ≤ upper M L ε 11 j := by
      calc M ^ 11 * L = M ^ 11 * M ^ j * (L / M ^ j) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1 < M ^ 11 := one_lt_pow₀ hM (by norm_num)
    nlinarith
  have h2 : 1 ≤ L / M ^ j := (one_le_div (by positivity)).2 h1
  have h3 := Real.one_le_rpow h2 hε
  refine ⟨?_, ?_, h1⟩
  · rw [upper, gap, max_eq_right h2]; ring
  · rw [gap, max_eq_right h2]
    calc M ^ j = 1 * M ^ j * 1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hM.le

open scoped Classical in
/-- The exponent of the thickness: nearly one for every label for two or three labels, and an eighth
in general, with the loss of the exceptional labels. -/
def thin (ι : Type) [Fintype ι] (T : Finset ι) : ℝ :=
  if Fintype.card ι ≤ 3 ∧ T = ∅ then 29/30 * Fintype.card ι
  else max 0 ((Fintype.card ι : ℝ) / 8 - 3 * #T)

theorem thin_nonneg (T : Finset ι) : 0 ≤ thin ι T := by
  unfold thin; split_ifs
  · positivity
  · exact le_max_left _ _

theorem thin_le (T : Finset ι) : thin ι T ≤ Fintype.card ι := by
  have h1 : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h2 : (0:ℝ) ≤ #T := Nat.cast_nonneg _
  unfold thin; split_ifs
  · linarith
  · exact max_le h1 (by linarith)

theorem thin_many (T : Finset ι) (h : 4 ≤ Fintype.card ι) :
    thin ι T = max 0 ((Fintype.card ι : ℝ) / 8 - 3 * #T) := by
  classical
  exact ite_eq_right fun h' => absurd h'.1 (by omega)

open scoped Classical in
/-- The numbers of one layer are below the fixed fraction of the rank. -/
theorem layer_le {y : ι × Fin 3 → ℤ} {u V g : ℝ} (hu : 0 ≤ u) (h : u ≤ V)
    (hV : 3 * (g + 4 * (Fintype.card ι * u)) ≤ V) (hg : g ≤ V) (hρ : ρ ≤ 1.0001)
    (T : Finset ι) (hT : ∀ i ∉ T, mask 0 i) (hτ : ∀ i ∉ T, τ 0 < y (i, 0) ∧ (y (i, 0) : ℝ) ≤ τ 0 + Λ) :
    2 * ρ * (contraction Set.univ y u + (large Set.univ y u + #{q | Jam y g h q} : ℕ)) +
      (if Λ ≤ V then thin ι T else 0) ≤ 0.9977 * rankAt (rows mask) (offset mask τ) y V := by
  have h1 := contracted_rank (hasDifference (mask := mask) (τ := τ)) y h
  have h2 := large_le Set.univ y u
  have h3 := contraction_add Set.univ y u
  have h4 := jam_rank (mask := mask) (τ := τ) hu h hV hg (univ.filter fun q => Jam y g h q)
    fun q hq => (mem_filter.1 hq).2
  have h5 : #{q | Jam y g h q} ≤ Fintype.card (Cluster Set.univ y u) := card_filter_le _ _
  have c1 := congrArg (Nat.cast (R := ℝ)) h1
  have c2 := (Nat.cast_le (α := ℝ)).2 h2
  have c3 := congrArg (Nat.cast (R := ℝ)) h3
  have c5 := (Nat.cast_le (α := ℝ)).2 h5
  have n1 : (0:ℝ) ≤ contraction Set.univ y u := Nat.cast_nonneg _
  have n2 : (0:ℝ) ≤ large Set.univ y u := Nat.cast_nonneg _
  have n3 : (0:ℝ) ≤ #{q | Jam y g h q} := Nat.cast_nonneg _
  push_cast at c1 c2 c3 ⊢
  have e1 : 2 * ρ * ((contraction Set.univ y u : ℝ) + (large Set.univ y u + #{q | Jam y g h q})) ≤
      2.0002 * ((contraction Set.univ y u : ℝ) + (large Set.univ y u + #{q | Jam y g h q})) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have base : 2 * ρ * ((contraction Set.univ y u : ℝ) + (large Set.univ y u + #{q | Jam y g h q})) +
      0 ≤ 0.9977 * rankAt (rows mask) (offset mask τ) y V := by
    linarith
  split_ifs with hΛ
  · by_cases hs : Fintype.card ι ≤ 3 ∧ T = ∅
    · obtain ⟨hs, rfl⟩ := hs
      have hd (k l : ι) : |(y (k, 0) : ℝ) - y (l, 0)| ≤ V := by
        have h1 := hτ k (notMem_empty k)
        have h2 := hτ l (notMem_empty l)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hj : #{q | Jam y g h q} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ hq =>
        absurd (jam_four hu h hV hd hq) (by omega))
      have h6 := thin_rank (mask := mask) (τ := τ) hu h hV ∅ hT
        (fun i hi => by
          have h1 := hτ i hi
          exact abs_le.2 ⟨by linarith, by linarith⟩) (fun i _ k _ => hd i k) ∅ (by simp)
      have e2 : (thin ι (∅ : Finset ι)) = 29/30 * Fintype.card ι := by
        classical
        exact ite_eq_left ⟨hs, rfl⟩
      have hW : contraction Set.univ y u ≤ Fintype.card ι := Nat.sub_le _ _
      have hl : large Set.univ y u ≤ 1 := by omega
      have cW := (Nat.cast_le (α := ℝ)).2 hW
      rw [e2]
      rw [hj, Nat.cast_zero] at e1 n3 ⊢
      rw [card_empty, card_empty, Nat.cast_zero] at h6
      rcases Nat.eq_zero_or_pos (large Set.univ y u) with h0 | h0
      · rw [h0, Nat.cast_zero] at e1 ⊢
        linarith
      · have h7 : contraction Set.univ y u = 3 := by omega
        have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
        have h8 : 0 < Fintype.card (Cluster Set.univ y u) :=
          Fintype.card_pos_iff.2 ⟨cluster Set.univ y u (Classical.arbitrary ι)⟩
        omega
    rw [thin, ite_eq_right (by classical exact hs)]
    rcases le_total ((Fintype.card ι : ℝ) / 8 - 3 * #T) 0 with h0 | h0
    · rw [max_eq_left h0]; exact base
    · rw [max_eq_right h0]
      have h6 := thin_rank (mask := mask) (τ := τ) hu h hV T hT
        (fun i hi => by
          have h1 := hτ i hi
          exact abs_le.2 ⟨by linarith, by linarith⟩)
        (fun i hi k hk => by
          have h1 := hτ i hi
          have h2 := hτ k hk
          exact abs_le.2 ⟨by linarith, by linarith⟩)
        (univ.filter fun q => Jam y g h q) fun q hq => (mem_filter.1 hq).2
      have n4 : (0:ℝ) ≤ #T := Nat.cast_nonneg _
      linarith
  · exact base

variable [DecidableEq ι] {K : Frame ι} {D : Finset (Finset (Option ι))} {t : ℕ} {s : State ι}

/-- The cost with a possible fixed insertion outside the site clusters.
The blocking test is needed only for the active blocks. -/
theorem cost_active (hM : 15 ≤ M) (hd : (Fintype.card ι : ℝ) ≤ M) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1/10^6) (hL : 1 ≤ L) (hJ : ∀ j ∈ Icc 1 J, upper M L ε 11 j ≤ L)
    (T : Finset ι) (hT : ∀ i ∉ T, mask 0 i)
    (hτ : ∀ i ∉ T, τ 0 < position K.point (i, 0) ∧ (position K.point (i, 0) : ℝ) ≤ τ 0 + Λ)
    (hrel : ∀ f k, K.rel f k) (hnear : ∀ l, K.near l = M ^ l)
    (hfree : ∀ t s, Reach K 0 J (initial D) t s → t < J → ∀ C ∈ s.blocks, ∀ i,
      ¬ K.free (t+1) C i → ∀ a, ∃ k, k ≠ i ∧ some k ∈ C ∧
        |pair a (point (position K.point) i - point (position K.point) k)| ≤ gap M L ε (t+1))
    (hD : Family D) (hcov : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hwide : 1 ≤ J → ∀ C ∈ D, none ∈ C ∨ ∃ i k c, some i ∈ C ∧ some k ∈ C ∧
      M ^ J < |point (position K.point) i c - point (position K.point) k c|)
    (hr : Reach K 0 J (initial D) t s) :
    2 * Real.log (cost M L ρ ε J t s) + Real.log M * (thin ι T * #{j ∈ Icc 1 J | Λ ≤ M ^ j}) ≤
      (1 - 1/10^4) * energy (rows mask) (offset mask τ) L (position K.point) +
        100 * Fintype.card ι * Real.log M := by
  classical
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := by linarith
  set y := position K.point
  have hu (j : ℕ) : 0 ≤ lower M j := pow_nonneg hM0.le _
  have scale (j) (hj : j ∈ Icc 1 J) := upper_gap hM1 hε hε1 hL (hJ j hj)
  have hdu (j) (hj : j ∈ Icc 1 J) : Fintype.card ι * lower M j ≤ M ^ j := by
    have e : M * lower M j = M ^ j := by
      rw [lower, ← pow_succ', Nat.sub_add_cancel (mem_Icc.1 hj).1]
    rw [← e]; exact mul_le_mul_of_nonneg_right hd (hu j)
  have hlu (j) (hj : j ∈ Icc 1 J) : lower M j ≤ M ^ j := pow_le_pow_right₀ hM1.le (Nat.sub_le _ _)
  have hgV (j) (hj : j ∈ Icc 1 J) : gap M L ε j ≤ upper M L ε 11 j := by
    obtain ⟨h1, h2, -⟩ := scale j hj
    have := pow_pos hM0 j
    rw [h1]; nlinarith
  have hjV (j) (hj : j ∈ Icc 1 J) : M ^ j ≤ upper M L ε 11 j := (scale j hj).2.1.trans (hgV j hj)
  have huV (j) (hj : j ∈ Icc 1 J) : lower M j ≤ upper M L ε 11 j := (hlu j hj).trans (hjV j hj)
  have h3V (j) (hj : j ∈ Icc 1 J) : 3 * (gap M L ε j + 4 * (Fintype.card ι * lower M j)) ≤
      upper M L ε 11 j := by
    obtain ⟨h1, h2, -⟩ := scale j hj
    have h3 := hdu j hj
    have := pow_pos hM0 j
    rw [h1]; nlinarith
  let ℓ (j : ℕ) : ℕ := if hj : j ∈ Icc 1 J then burden y (gap M L ε j) (huV j hj) else 0
  have hMJ : M ^ J ≤ L := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · simpa using hL
    · exact (scale J (mem_Icc.2 ⟨h, le_rfl⟩)).2.2
  have hcost := log_cost_le (ρ := ρ) (ε := ε) (ℓ := ℓ) hM1 hρ0 hε hMJ hnear hD
    (fun t s hs ht hc => by
      have hj : t + 1 ∈ Icc 1 J := mem_Icc.2 ⟨by omega, ht⟩
      simp only [ℓ]
      rw [dite_eq_left hj]
      exact burden_active hM1.le hrel hnear (hfree t s hs ht) hcov (hwide (by omega)) (hu _)
        (huV _ hj) (hdu _ hj) ((hdu _ hj).trans (pow_le_pow_right₀ hM1.le ht)) (hjV _ hj) hs hc) hr
  let a (j : ℕ) : ℝ := if hj : j ∈ Icc 1 J then
    2 * ρ * (contraction Set.univ y (lower M j) + (large Set.univ y (lower M j) +
      #{q | Jam y (gap M L ε j) (huV j hj) q} : ℕ)) + (if Λ ≤ M ^ j then thin ι T else 0) else 0
  have hth : 0 ≤ thin ι T := thin_nonneg T
  have hcharge := layer_charge_free (r := fun w => (rankAt (rows mask) (offset mask τ) y w : ℝ))
    (c := fun w => (contraction Set.univ y w : ℝ)) (N := Fintype.card ι) (a := a) hM1 hL hρ0 hρ hε
    hε1 (by norm_num : 1 ≤ 11) le_rfl (fun _ _ h => Nat.cast_le.2 (rankAt_mono _ _ _ h))
    (fun _ _ h => Nat.cast_le.2 (contraction_mono _ _ h)) (fun _ => Nat.cast_nonneg _)
    (fun w => by
      have := contracted_rank (hasDifference (mask := mask) (τ := τ)) y (le_refl w)
      exact_mod_cast (by omega : 3 * contraction Set.univ y w ≤ rankAt (rows mask) (offset mask τ) y w))
    (fun w => by
      have := rankAt_le (rows mask) (offset mask τ) y w
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at this
      exact_mod_cast this) hJ (fun j hj => by
      simp only [a]
      rw [dite_eq_left hj]
      refine le_trans (add_le_add le_rfl ?_) (layer_le (Λ := Λ) (hu j) (huV j hj) (h3V j hj)
        (hgV j hj) hρ T hT hτ)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (hjV j hj)) h2
      · exact hth
      · exact le_rfl)
  have hsum : ∑ j ∈ Icc 1 J, (a j + 4 * ρ * ((contraction Set.univ y (upper M L ε 11 j) : ℝ) -
      contraction Set.univ y (lower M j))) =
        2 * ρ * ∑ j ∈ Icc 1 J, (ℓ j : ℝ) + thin ι T * #{j ∈ Icc 1 J | Λ ≤ M ^ j} := by
    rw [mul_sum, card_filter, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [a, ℓ]
    rw [dite_eq_left hj, dite_eq_left hj, burden]
    have h1 := contraction_mono Set.univ y (huV j hj)
    push_cast [Nat.cast_sub h1]
    split_ifs <;> ring
  rw [hsum] at hcharge
  have e : energy (rows mask) (offset mask τ) L y =
      ∫ w in (1:ℝ)..L, (rankAt (rows mask) (offset mask τ) y w : ℝ) / w := rfl
  rw [e]
  linarith

/-- Theorem B: the cost of a reachable state, with the gain of a thin layer. -/
theorem cost_energy (hM : 15 ≤ M) (hd : (Fintype.card ι : ℝ) ≤ M) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1/10^6) (hL : 1 ≤ L) (hJ : ∀ j ∈ Icc 1 J, upper M L ε 11 j ≤ L)
    (T : Finset ι) (hT : ∀ i ∉ T, mask 0 i)
    (hτ : ∀ i ∉ T, τ 0 < position K.point (i, 0) ∧ (position K.point (i, 0) : ℝ) ≤ τ 0 + Λ)
    (hrel : ∀ f k, K.rel f k) (hnear : ∀ l, K.near l = M ^ l)
    (hfree : ∀ l C i, none ∉ C → ¬ K.free l C i → ∀ a, ∃ k, k ≠ i ∧ some k ∈ C ∧
      |pair a (point (position K.point) i - point (position K.point) k)| ≤ gap M L ε l)
    (hD : Family D) (h1D : ∀ C ∈ D, none ∉ C) (hcov : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hwide : 1 ≤ J → ∀ C ∈ D, ∃ i k c, some i ∈ C ∧ some k ∈ C ∧
      M ^ J < |point (position K.point) i c - point (position K.point) k c|)
    (hr : Reach K 0 J (initial D) t s) :
    2 * Real.log (cost M L ρ ε J t s) + Real.log M * (thin ι T * #{j ∈ Icc 1 J | Λ ≤ M ^ j}) ≤
      (1 - 1/10^4) * energy (rows mask) (offset mask τ) L (position K.point) +
        100 * Fintype.card ι * Real.log M := by
  exact cost_active hM hd hρ0 hρ hε hε1 hL hJ T hT hτ hrel hnear
    (fun t _ hs _ C hC i => hfree (t+1) C i (none_reach h1D hs C hC)) hD hcov
    (fun hj C hC => .inr (hwide hj C hC)) hr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
