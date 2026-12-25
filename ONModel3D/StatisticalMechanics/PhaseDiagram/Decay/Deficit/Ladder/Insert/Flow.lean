module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Price
import Mathlib.Algebra.Order.Star.Real

/-! The costs of the drifts: the contraction of a low table with a noise matrix and the
product of two low tables with the current tables, as prefix products over the observations. See
positive/insert.md, the sections on the drift, and positive/creation.md (4), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {V O C : Type} [Fintype V] [DecidableEq V] {b b' n : ℕ} (Λ : Scale V)
  [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]

/-- A noise matrix is small on the windows of the old slots. -/
def FlowGain (r₀ m : ℕ) (H : Matrix (O × Old V n) C ℝ) (h e : ℝ) : Prop :=
  norm 4 H ≤ h ∧ ∀ i < m, ∀ s t, norm 4 (rowPart (fun p : O × Old V n =>
    oldLabel Λ (width Λ (r₀*2^i)) s p.2) t H) ≤ h * decay r₀ i e

/-- The contraction of a low table with a noise matrix. The gain is on one of the two factors. -/
theorem drift_price {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {H : Matrix (O × Old V n) C ℝ} {α η : ℝ}, norm 4 K ≤ α →
          norm 4 H ≤ η → Level (fun o y c => H (o,y) c) →
          (NewGain Λ r₀ m 4 K α (((b:ℝ)+3)/2) ∨ FlowGain Λ r₀ m H η ((b:ℝ)+3)) →
          (prefixCosting C).le (insertion Λ P (driftTable time K H))
            (D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * η))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ time {K H α η} hK hH hs hg => ?_⟩
  have hα := (norm_nonneg 4 K).trans hK
  have hη := (norm_nonneg 4 H).trans hH
  refine h Λ (prefixCosting C) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := driftTable time K H) (fun k x y c i => ?_) (mul_nonneg hα hη) ?_ fun i hi a s δ => ?_
  · simp only [driftTable]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (hs o k y c i.2)
  · exact (prefixCosting C).mono (mul_le_mul hK hH (norm_nonneg 4 H) hα) (cost_drift_free time K H)
  · have hd := decay_nonneg r₀ i (((b:ℝ)+3)/2)
    change (prefixCosting C).le _ (α * η * decay r₀ i (((b:ℝ)+3)/2))
    rcases hg with hg | hg
    · have h1 := contract_max K H (newLabel Λ (width Λ (r₀*2^i)) a δ)
        (oldLabel Λ (width Λ (r₀*2^i)) s) time (mul_nonneg hα hd) (hg.2 i hi a δ)
      refine (prefixCosting C).mono ?_ (cost_drift Λ h1)
      calc _ ≤ α * decay r₀ i (((b:ℝ)+3)/2) * η := mul_le_mul_of_nonneg_left hH (mul_nonneg hα hd)
        _ = _ := by ring
    · have h1 := contract_mix K H (newLabel Λ (width Λ (r₀*2^i)) a δ)
        (oldLabel Λ (width Λ (r₀*2^i)) s) time (hg.2 i hi s)
      refine (prefixCosting C).mono ?_ (cost_drift Λ h1)
      have h2 : √(norm 4 H * (η * decay r₀ i ((b:ℝ)+3))) ≤ η * decay r₀ i (((b:ℝ)+3)/2) := by
        refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hη hd, ?_⟩
        rw [mul_pow, decay_sq, mul_div_cancel₀ _ two_ne_zero, sq η, mul_assoc]
        exact mul_le_mul_of_nonneg_right hH (mul_nonneg hη (decay_nonneg _ _ _))
      calc _ ≤ α * (η * decay r₀ i (((b:ℝ)+3)/2)) := mul_le_mul hK h2 (Real.sqrt_nonneg _) hα
        _ = _ := by ring

/-- The number which pays for a double insertion on a pair of windows: the new windows of the
low table `K` against the bounds `B` of the old windows. -/
def pairSum (Λ : Scale V) (w : ℕ) (K : Matrix O (Fin b → V) ℝ) (a : Fin b) (δ : Fin 3)
    (B : Fin (Λ.T / w + 4) → ℝ) : ℝ :=
  √(∑ t, norm 4 (columnPart (newLabel Λ w a δ) t K) ^ 2 * B t ^ 2)

/-- The product of two low tables with the current tables. On each group of new slots the sum over
the windows has to gain. -/
theorem twin_price {A : ℝ} (hA : 1 ≤ A) (b b' : ℕ) [NeZero b] [NeZero (b+b')] : ∃ D, 0 < D ∧
    ∀ {V O C : Type} [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype C]
      [DecidableEq C] {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ (b+b') n r₀ m →
      ∀ (P : ∀ k, Pick (b+b') k → Prop) [∀ k, DecidablePred (P k)] (time : O → ℕ)
        {K : Matrix O (Fin b → V) ℝ} {L : Matrix O (Fin b' → V) ℝ}
        {G : O → Matrix (Old V n) C ℝ} {α β B₀ : ℝ}, norm 4 K ≤ α → norm 4 L ≤ β → 0 ≤ B₀ →
          (∀ o, norm 4 (G o) ≤ B₀) → Level (fun o => G o) →
          ∀ (B : ∀ i, Fin 2 → Fin (Λ.T / width Λ (r₀*2^i) + 4) → ℝ),
          (∀ i < m, ∀ s o t, norm 4 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t (G o)) ≤ B i s t) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) K a δ (B i s) ≤
            α * B₀ * decay r₀ i ((((b+b' : ℕ) : ℝ)+3)/2)) →
          (∀ i < m, ∀ s a δ, pairSum Λ (width Λ (r₀*2^i)) L a δ (B i s) ≤
            β * B₀ * decay r₀ i ((((b+b' : ℕ) : ℝ)+3)/2)) →
          (prefixCosting C).le (insertion Λ P (twinTable time K L G))
            (D * ((Λ.v^(b+b'))⁻¹ * √((r₀:ℝ)^(b+b')) * (α * β * B₀))) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA (b+b')
  refine ⟨D,hD,fun {V O C} _ _ _ _ _ _ {Λ n r₀ m} hΛ hr P _ time {K L G α β B₀} hK hL hB0 hG hs B hB
    h1 h2 => ?_⟩
  have hα := (norm_nonneg 4 K).trans hK
  have hβ := (norm_nonneg 4 L).trans hL
  refine h Λ (prefixCosting C) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := twinTable time K L G) (fun k x y c i => ?_) (by positivity) ?_ fun i hi a s δ => ?_
  · simp only [twinTable]
    exact sum_congr rfl fun o _ => congrArg (_ * ·) (hs o k y c i.2)
  · refine (prefixCosting C).mono ?_ (cost_twin_free time K L G hB0 hG)
    calc _ ≤ β * (α * B₀) := mul_le_mul hL (mul_le_mul_of_nonneg_right hK hB0)
          (mul_nonneg (norm_nonneg 4 K) hB0) hβ
      _ = _ := by ring
  · change (prefixCosting C).le _ (α * β * B₀ * decay r₀ i ((((b+b' : ℕ) : ℝ)+3)/2))
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · refine (prefixCosting C).mono ?_ (cost_twin_first Λ (insert_two K L G _ _ time (hB i hi s)))
      calc _ ≤ β * (α * B₀ * decay r₀ i ((((b+b' : ℕ) : ℝ)+3)/2)) :=
            mul_le_mul hL (h1 i hi s a δ) (Real.sqrt_nonneg _) hβ
        _ = _ := by ring
    · refine (prefixCosting C).mono ?_ (cost_twin_second Λ (insert_two L K G _ _ time (hB i hi s)))
      calc _ ≤ α * (β * B₀ * decay r₀ i ((((b+b' : ℕ) : ℝ)+3)/2)) :=
            mul_le_mul hK (h2 i hi s a δ) (Real.sqrt_nonneg _) hα
        _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
