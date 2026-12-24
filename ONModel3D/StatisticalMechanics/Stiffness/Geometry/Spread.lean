module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Trail
import Mathlib.Tactic.Linarith

/-! The family of cone paths with uniform length and slopes is spread out. A site
at distance r lies on at most a fraction of order r to the power minus two of
the paths, and is the end of at most a fraction of order n to the power minus
three, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {u z : Site} {i : Fin 3} {b : Bool} {n m p q : ℕ} {ω : ℕ × ℕ × ℕ}

/-- The lengths and slopes, all with the same probability. -/
def slopes (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc n (2*n) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)

theorem mem_slopes : ω ∈ slopes n ↔ (n ≤ ω.1 ∧ ω.1 ≤ 2*n) ∧ ω.2.1 ≤ n ∧ ω.2.2 ≤ n := by
  simp only [slopes, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]

theorem slopes_card (n : ℕ) : (slopes n).card = (n+1)^3 := by
  simp only [slopes, Finset.card_product, Nat.card_Icc, Finset.card_range]
  rw [show 2*n+1-n = n+1 by omega]
  ring

private theorem drift_count (hn : 0 < n) (hm : 1 ≤ m) (hm' : m ≤ 2*n) (p : ℕ) :
    ((Finset.range (n+1)).filter fun α => drift n m α = p).card * m ≤ 6*n := by
  let S := (Finset.range (n+1)).filter fun α => drift n m α = p
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card * m ≤ _
    simp [h]
  have hs : S ⊆ Finset.Icc (S.min' h) (S.min' h + 4*n/m) := by
    intro α hα
    have h₀ := S.min'_mem h
    have hle := S.min'_le α hα
    refine Finset.mem_Icc.mpr ⟨hle, ?_⟩
    have e₁ : drift n m α = p := (Finset.mem_filter.mp hα).2
    have e₀ : drift n m (S.min' h) = p := (Finset.mem_filter.mp h₀).2
    have hpos : 0 < 4*n := by omega
    have l₁ : p * (4*n) ≤ m * S.min' h := e₀ ▸ Nat.div_mul_le_self _ _
    have l₂ : m * α < (p+1) * (4*n) := by
      rw [← e₁]
      exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hpos
    have : α - S.min' h ≤ 4*n/m := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.sub_mul]
      have : (p+1) * (4*n) = p * (4*n) + 4*n := by ring
      rw [mul_comm α, mul_comm (S.min' h)]
      omega
    omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  have hc' : S.card ≤ 4*n/m+1 := by
    generalize 4*n/m = t at hc ⊢
    omega
  calc S.card * m ≤ (4*n/m+1) * m := Nat.mul_le_mul_right _ hc'
    _ = 4*n/m*m + m := by ring
    _ ≤ 6*n := by have := Nat.div_mul_le_self (4*n) m; omega

/-- The slopes for which the transverse position is `p` just before or at distance `m`. -/
private def hits (n m p : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun α => drift n m α = p ∨ drift n (m-1) α = p

private theorem hits_card (hn : 0 < n) (hm : 1 ≤ m) (hm' : m ≤ 2*n) (p : ℕ) :
    (hits n m p).card * m ≤ 18*n := by
  have h₁ := drift_count hn hm hm' p
  have h₂ : ((Finset.range (n+1)).filter fun α => drift n (m-1) α = p).card * m ≤ 12*n := by
    rcases hm.eq_or_lt with rfl | hm
    · have := Finset.card_filter_le (Finset.range (n+1)) fun α => drift n (1-1) α = p
      rw [Finset.card_range] at this
      omega
    · have h := drift_count hn (m := m-1) (by omega) (by omega) p
      calc _ ≤ ((Finset.range (n+1)).filter fun α => drift n (m-1) α = p).card * (2*(m-1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (((Finset.range (n+1)).filter fun α => drift n (m-1) α = p).card * (m-1)) := by ring
        _ ≤ _ := by omega
  have h₃ : (hits n m p).card ≤ ((Finset.range (n+1)).filter fun α => drift n m α = p).card +
      ((Finset.range (n+1)).filter fun α => drift n (m-1) α = p).card := by
    rw [hits, Finset.filter_or]
    exact Finset.card_union_le _ _
  have := Nat.mul_le_mul_right m h₃
  rw [add_mul] at this
  omega

/-- The position of a site of a path relative to the axis. -/
theorem trail_spot (hω : ω ∈ slopes n) (hn : 0 < n) (hz : z ∈ trail u i b n ω) (hzu : z ≠ u) :
    ∃ m p q, 1 ≤ m ∧ m ≤ ω.1 ∧ 4*p ≤ m ∧ 4*q ≤ m ∧ z = spot u i b m p q ∧
      (drift n m ω.2.1 = p ∨ drift n (m-1) ω.2.1 = p) ∧
      (drift n m ω.2.2 = q ∨ drift n (m-1) ω.2.2 = q) := by
  obtain ⟨_, h₁, h₂⟩ := mem_slopes.mp hω
  rcases mem_trail.mp hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj'
    · rw [drift_zero, drift_zero, spot_zero] at hzu
      exact (hzu rfl).elim
    · exact ⟨j, _, _, hj', hj, drift_le hn h₁ j, drift_le hn h₂ j, rfl, .inl rfl, .inl rfl⟩
  · exact ⟨j+1, _, _, by omega, hj, (drift_le hn h₁ j).trans (by omega),
      (drift_le hn h₂ j).trans (by omega), rfl, .inr rfl, .inr rfl⟩
  · exact ⟨j+1, _, _, by omega, hj, drift_le hn h₁ (j+1),
      (drift_le hn h₂ j).trans (by omega), rfl, .inl rfl, .inr rfl⟩

theorem trail_near (hω : ω ∈ slopes n) (hn : 0 < n) (hz : z ∈ trail u i b n ω) :
    dist z u ≤ 2*(n:ℝ) := by
  by_cases h : z = u
  · rw [h, dist_self]; positivity
  obtain ⟨m, p, q, _, hm, hp, hq, rfl, _⟩ := trail_spot hω hn hz h
  rw [spot_dist (by omega) (by omega)]
  exact_mod_cast hm.trans (mem_slopes.mp hω).1.2

theorem trail_count (hn : 0 < n) (u z : Site) (i : Fin 3) (b : Bool) :
    (((slopes n).filter fun ω => z ∈ trail u i b n ω).card : ℝ) * (1 + dist z u)^2 ≤
      1296 * (slopes n).card := by
  by_cases hzu : z = u
  · rw [hzu, dist_self]
    have : (((slopes n).filter fun ω => u ∈ trail u i b n ω).card : ℝ) ≤ (slopes n).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h₀ : (0:ℝ) ≤ (slopes n).card := Nat.cast_nonneg _
    linarith
  rcases ((slopes n).filter fun ω => z ∈ trail u i b n ω).eq_empty_or_nonempty with h | ⟨ω₀, h₀⟩
  · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨hω₀, h₀⟩ := Finset.mem_filter.mp h₀
  obtain ⟨m, p, q, hm, hm', hp, hq, rfl, _⟩ := trail_spot hω₀ hn h₀ hzu
  have hm₂ : m ≤ 2*n := hm'.trans (mem_slopes.mp hω₀).1.2
  have hs : ((slopes n).filter fun ω => spot u i b m p q ∈ trail u i b n ω) ⊆
      Finset.Icc n (2*n) ×ˢ hits n m p ×ˢ hits n m q := by
    intro ω hω
    obtain ⟨hω, h⟩ := Finset.mem_filter.mp hω
    obtain ⟨m', p', q', _, _, _, _, he, h₁, h₂⟩ := trail_spot hω hn h hzu
    obtain ⟨rfl, rfl, rfl⟩ := spot_inj he
    obtain ⟨h₃, h₄, h₅⟩ := mem_slopes.mp hω
    simp only [Finset.mem_product, Finset.mem_Icc, hits, Finset.mem_filter, Finset.mem_range]
    exact ⟨h₃, ⟨by omega, h₁⟩, ⟨by omega, h₂⟩⟩
  have hc := Finset.card_le_card hs
  simp only [Finset.card_product, Nat.card_Icc] at hc
  rw [show 2*n+1-n = n+1 by omega] at hc
  have hP := hits_card hn hm hm₂ p
  have hQ := hits_card hn hm hm₂ q
  have key : ((slopes n).filter fun ω => spot u i b m p q ∈ trail u i b n ω).card * (1+m)^2 ≤
      1296 * (slopes n).card := by
    rw [slopes_card]
    calc _ ≤ ((n+1) * ((hits n m p).card * (hits n m q).card)) * (2*m)^2 :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) 2)
      _ = 4 * (n+1) * (((hits n m p).card * m) * ((hits n m q).card * m)) := by ring
      _ ≤ 4 * (n+1) * ((18*n) * (18*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hQ)
      _ = 1296 * ((n+1) * (n*n)) := by ring
      _ ≤ 1296 * ((n+1) * ((n+1)*(n+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul (by omega) (by omega)))
      _ = _ := by ring
  rw [spot_dist (by omega) (by omega)]
  exact_mod_cast key

theorem tip_count (hn : 0 < n) (u z : Site) (i : Fin 3) (b : Bool) :
    (((slopes n).filter fun ω => tip u i b n ω = z).card : ℝ) * (n:ℝ)^3 ≤
      36 * (slopes n).card := by
  rcases ((slopes n).filter fun ω => tip u i b n ω = z).eq_empty_or_nonempty with h | ⟨ω₀, h₀⟩
  · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨hω₀, rfl⟩ := Finset.mem_filter.mp h₀
  obtain ⟨⟨hk, hk'⟩, _, _⟩ := mem_slopes.mp hω₀
  have hs : ((slopes n).filter fun ω => tip u i b n ω = tip u i b n ω₀) ⊆
      {ω₀.1} ×ˢ ((Finset.range (n+1)).filter fun α => drift n ω₀.1 α = drift n ω₀.1 ω₀.2.1) ×ˢ
        ((Finset.range (n+1)).filter fun α => drift n ω₀.1 α = drift n ω₀.1 ω₀.2.2) := by
    intro ω hω
    obtain ⟨hω, h⟩ := Finset.mem_filter.mp hω
    obtain ⟨h₁, h₂, h₃⟩ := spot_inj h
    obtain ⟨_, h₄, h₅⟩ := mem_slopes.mp hω
    rw [h₁] at h₂ h₃
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
    exact ⟨h₁, ⟨by omega, h₂⟩, ⟨by omega, h₃⟩⟩
  have hc := Finset.card_le_card hs
  simp only [Finset.card_product, Finset.card_singleton, one_mul] at hc
  have hP := drift_count hn (hn.trans_le hk) hk' (drift n ω₀.1 ω₀.2.1)
  have hQ := drift_count hn (hn.trans_le hk) hk' (drift n ω₀.1 ω₀.2.2)
  have hP' := (Nat.mul_le_mul_left _ hk).trans hP
  have hQ' := (Nat.mul_le_mul_left _ hk).trans hQ
  have key : ((slopes n).filter fun ω => tip u i b n ω = tip u i b n ω₀).card * n^3 ≤
      36 * (slopes n).card := by
    rw [slopes_card]
    calc _ ≤ _ * n^3 := Nat.mul_le_mul_right _ hc
      _ = n * ((((Finset.range (n+1)).filter fun α => drift n ω₀.1 α =
            drift n ω₀.1 ω₀.2.1).card * n) * (((Finset.range (n+1)).filter fun α =>
            drift n ω₀.1 α = drift n ω₀.1 ω₀.2.2).card * n)) := by ring
      _ ≤ n * ((6*n) * (6*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hP' hQ')
      _ = 36 * n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  exact_mod_cast key

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
