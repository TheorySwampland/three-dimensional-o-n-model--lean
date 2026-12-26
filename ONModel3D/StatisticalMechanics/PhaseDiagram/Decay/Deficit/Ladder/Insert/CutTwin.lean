module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Permute
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The increments of the product of two low tables with the current tables, on a segment of
the time. See positive/insert.md, the product of two low matrices and the rough estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b b' n r₀ m : ℕ}
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

omit [DecidableEq O] in
theorem pairSum_within (Λ : Scale V) (time : O → ℕ) (J : Finset ℕ) (w : ℕ)
    (K : Matrix O (Fin b → V) ℝ) (a : Fin b) (δ : Fin 3) (B : Fin (Λ.T / w + 4) → ℝ) :
    pairSum Λ w (within time J K) a δ B ≤ pairSum Λ w K a δ B := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine pow_le_pow_left₀ (norm_nonneg 4 _) ?_ 2
  have h : columnPart (newLabel Λ w a δ) t (within time J K) =
      within time J (columnPart (newLabel Λ w a δ) t K) := by
    refine Matrix.ext fun o x => ?_
    simp only [columnPart_apply, within, of_apply]
    split_ifs <;> rfl
  rw [h]
  exact norm_within_le time J _

/-- The product of two low tables with the current tables on a segment, for any ordering
of the new slots and any upper bound on the split cost. -/
theorem twin_segment_any {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m T : ℕ}, Λ.A = A → Ranks Λ (b+b') n r₀ m →
      ∀ (π : Equiv.Perm (Fin (b+b'))) (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α β B₀ θ E : ℝ}, norm 4 K ≤ α → norm 4 L ≤ β →
          Level (fun o => G o) → 0 ≤ θ → θ ≤ 1 →
          (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E →
          ∀ (B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ),
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (G o)) ≤ B i s t) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) K a δ (B i s) ≤ α * B₀ * decay r₀ i E) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) L a δ (B i s) ≤ β * B₀ * decay r₀ i E) →
          ∀ J : Finset ℕ, (∀ j ∈ J, j < T) → ∀ {x : ℝ}, 0 ≤ x → x ≤ α * β * B₀ →
            (prefixCosting C).le (twinTable time (within time J K) (within time J L) G) x →
            Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (arrange π (twinStep time K L G j)) z i)
              (· ∈ J) (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')) * (x^(1-θ) * (α * β * B₀)^θ))) := by
  obtain ⟨D,hD,h⟩ := insertion_mix hA (b+b')
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m T} hΛ hr π P _ time {K L G α β B₀ θ E} hK hL hs
    hθ hθ1 hE B hB g1 g2 J hJ {x} hx hxf h1 => ?_⟩
  have hα := (norm_nonneg 4 K).trans hK
  have hβ := (norm_nonneg 4 L).trans hL
  set K' := within time J K
  set L' := within time J L
  have hK' : norm 4 K' ≤ α := (norm_within_le time J K).trans hK
  have hL' : norm 4 L' ≤ β := (norm_within_le time J L).trans hL
  have hev : Even (twinTable time K' L' G) := fun k x y c i => by
    simp only [twinTable]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (hs o k y c i.2)
  have h2 := h (Λ := Λ) (prefixCosting C) hΛ hr P (hev.arrange π) hx hxf hθ hθ1 hE (cost_arrange π h1)
    fun i hi a s δ => by
      refine cost_blocks_arrange _ _ _ _ _ π fun a => ?_
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · refine (prefixCosting C).mono ?_ (cost_twin_first Λ (insert_two K' L' G _ _ time (hB i hi s)))
        calc _ ≤ β * (α * B₀ * decay r₀ i E) := mul_le_mul hL'
              ((pairSum_within Λ time J _ K a δ (B i s)).trans (g1 i hi s a δ)) (Real.sqrt_nonneg _) hβ
          _ = _ := by ring
      · refine (prefixCosting C).mono ?_ (cost_twin_second Λ (insert_two L' K' G _ _ time (hB i hi s)))
        calc _ ≤ α * (β * B₀ * decay r₀ i E) := mul_le_mul hK'
              ((pairSum_within Λ time J _ L a δ (B i s)).trans (g2 i hi s a δ)) (Real.sqrt_nonneg _) hα
          _ = _ := by ring
  have e1 (q : Split V (b+b') n) (i : C) (o : O) : K' o (fun a => q.2.1 (Fin.castAdd b' a)) *
      L' o (fun a => q.2.1 (Fin.natAdd b a)) * G o ⟨q.1,q.2.2⟩ i =
      if time o ∈ J then K o (fun a => q.2.1 (Fin.castAdd b' a)) *
        L o (fun a => q.2.1 (Fin.natAdd b a)) * G o ⟨q.1,q.2.2⟩ i else 0 := by
    simp only [K', L', within, of_apply]
    split_ifs <;> simp
  refine splits_of_insertion Λ P h2 hJ (fun h0 q i => ?_) fun j hj q i => ?_
  · simp only [arrange, Function.comp_apply, twinStep, twinTable, e1]
    exact (prefix_step time J fun o => K o (fun a => q.2.1 (π (Fin.castAdd b' a))) *
      L o (fun a => q.2.1 (π (Fin.natAdd b a))) * G o ⟨q.1,q.2.2⟩ i).1 h0
  · simp only [arrange, Function.comp_apply, twinStep, twinTable, e1]
    exact (prefix_step time J fun o => K o (fun a => q.2.1 (π (Fin.castAdd b' a))) *
      L o (fun a => q.2.1 (π (Fin.natAdd b a))) * G o ⟨q.1,q.2.2⟩ i).2 j hj


/-- The product of two low tables with the current tables on a segment, for any ordering
of the new slots. -/
theorem twin_segment_perm {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m T : ℕ}, Λ.A = A → Ranks Λ (b+b') n r₀ m →
      ∀ (π : Equiv.Perm (Fin (b+b'))) (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α β B₀ θ E : ℝ}, norm 4 K ≤ α → norm 4 L ≤ β → 0 ≤ B₀ →
          (∀ o, norm 4 (G o) ≤ B₀) → Level (fun o => G o) → 0 ≤ θ → θ ≤ 1 →
          (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E →
          ∀ (B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ),
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (G o)) ≤ B i s t) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) K a δ (B i s) ≤ α * B₀ * decay r₀ i E) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) L a δ (B i s) ≤ β * B₀ * decay r₀ i E) →
          ∀ J : Finset ℕ, (∀ j ∈ J, j < T) →
            Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (arrange π (twinStep time K L G j)) z i)
              (· ∈ J) (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')) * ((norm 4 (within time J K) *
                norm 4 (within time J L) * B₀)^(1-θ) * (α * β * B₀)^θ))) := by
  obtain ⟨D,hD,h⟩ := twin_segment_any hA b b'
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m T} hΛ hr π P _ time {K L G α β B₀ θ E} hK hL hB0 hG hs
    hθ hθ1 hE B hB g1 g2 J hJ => ?_⟩
  have hK' := (norm_within_le time J K).trans hK
  have hL' := (norm_within_le time J L).trans hL
  refine h hΛ hr π P time hK hL hs hθ hθ1 hE B hB g1 g2 J hJ
    (mul_nonneg (mul_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)) hB0)
    (mul_le_mul_of_nonneg_right (mul_le_mul hK' hL' (norm_nonneg 4 _) ((norm_nonneg _ _).trans hK)) hB0) ?_
  exact (prefixCosting C).mono (le_of_eq (by ring))
    (cost_twin_free time (within time J K) (within time J L) G hB0 hG)

/-- The product of two low tables with the current tables on a segment. -/
theorem twin_segment {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m T : ℕ}, Λ.A = A → Ranks Λ (b+b') n r₀ m →
      ∀ (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α β B₀ θ E : ℝ}, norm 4 K ≤ α → norm 4 L ≤ β → 0 ≤ B₀ →
          (∀ o, norm 4 (G o) ≤ B₀) → Level (fun o => G o) → 0 ≤ θ → θ ≤ 1 →
          (((b+b' : ℕ):ℝ)+3)/2 ≤ θ * E →
          ∀ (B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ),
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (G o)) ≤ B i s t) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) K a δ (B i s) ≤ α * B₀ * decay r₀ i E) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) L a δ (B i s) ≤ β * B₀ * decay r₀ i E) →
          ∀ J : Finset ℕ, (∀ j ∈ J, j < T) →
            Row.Splits T (fun j => Matrix.of fun z i => insertion Λ P (twinStep time K L G j) z i)
              (· ∈ J) (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')) * ((norm 4 (within time J K) *
                norm 4 (within time J L) * B₀)^(1-θ) * (α * β * B₀)^θ))) := by
  obtain ⟨D,hD,h⟩ := twin_segment_perm hA b b'
  exact ⟨D,hD,fun {_ _ _} _ _ _ _ _ _ {_ _ _ _ _} hΛ hr => h hΛ hr (Equiv.refl _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
