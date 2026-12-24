module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Surface
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strong field on one marked layer separates the two extensions of a
free column, ising-ii/center.md, lines 37–44. The four columns differ by the
couplings of the two extensions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange indicator pressure lock Bounded Cuts pin pinned potential Inside
  Outside continuous_exchange continuous_pin ratio_sub_le)

variable {N : ℕ+} {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] {u v : E → B}
  {β : ℝ} {m n h : ℕ}


/-- The couplings of the left extension. -/
def leftPart (h : ℕ) (β : ℝ) (m n : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ :=
  active h β 0 (m + n) - active h β m (m + n)

/-- The couplings of the right extension. -/
def rightPart (h : ℕ) (β : ℝ) (m n : ℕ) : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ :=
  active h β m h - active h β m (m + n)

omit [Fintype B] [Fintype E] [DecidableEq B] in
theorem active_split (h : ℕ) (β : ℝ) (m n : ℕ) :
    active (B := B) (E := E) h β m (m + n) + (leftPart h β m n + rightPart h β m n) =
      active h β 0 h := by
  funext e
  rcases e with e | e
  · have h1 := e.1.isLt
    simp only [leftPart, rightPart, active, Pi.add_apply, Pi.sub_apply, Sum.elim_inl, within]
    by_cases h2 : m ≤ (e.1 : ℕ) <;> by_cases h3 : (e.1 : ℕ) ≤ m + n
    · simp [h2, h3, show (e.1 : ℕ) ≤ h by omega]
    · simp [h2, h3, show (e.1 : ℕ) ≤ h by omega]
    · simp [h2, h3, show (e.1 : ℕ) ≤ h by omega]
    · omega
  · have h1 := e.1.isLt
    simp only [leftPart, rightPart, active, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, across]
    by_cases h2 : m ≤ (e.1 : ℕ) <;> by_cases h3 : (e.1 : ℕ) < m + n
    · simp [h2, h3, h1]
    · simp [h2, h3, h1]
    · simp [h2, h3, h1]
    · omega

/-- The sites before a layer. -/
def before (B : Type) [Fintype B] (h l : ℕ) : Finset (Fin (h + 1) × B) :=
  Finset.univ.filter fun x => (x.1 : ℕ) < l

omit [DecidableEq B] in
theorem mem_before {l : ℕ} {x : Fin (h + 1) × B} : x ∈ before B h l ↔ (x.1 : ℕ) < l := by
  simp [before]

omit [DecidableEq B] in
theorem mem_layer {l : ℕ} {x : Fin (h + 1) × B} : x ∈ layer B h l ↔ (x.1 : ℕ) = l := by
  simp [layer]

omit [Fintype E] [DecidableEq B] in
theorem cuts_layer (u v : E → B) (h l : ℕ) :
    Cuts (source u h) (sink v h) (before B h l) (layer B h l) := by
  intro e h1 h2
  rw [mem_layer] at h1 h2
  rw [mem_before, mem_before]
  rcases e with e | e
  · exact Iff.rfl
  · change (e.1 : ℕ) ≠ l at h1
    change (e.1 : ℕ) + 1 ≠ l at h2
    change (e.1 : ℕ) < l ↔ (e.1 : ℕ) + 1 < l
    omega

omit [DecidableEq B] in
theorem bounded_active (hβ : 0 ≤ β) (hdeg : ∀ d : B → ℝ, (∀ b, 0 ≤ d b) →
    ∑ e, (d (u e) + d (v e)) ≤ 4 * ∑ b, d b) (h p r : ℕ) :
    Bounded (source u h) (sink v h) (active h β p r) (6 * β) := by
  intro d hd
  have h1 (e : (Fin (h + 1) × E) ⊕ (Fin h × B)) :
      active h β p r e * (d (source u h e) + d (sink v h e)) ≤
        β * (d (source u h e) + d (sink v h e)) := by
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hd _) (hd _))
    rcases e with e | e
    · change within β p r e.1 ≤ β
      unfold within
      split
      · exact le_rfl
      · exact hβ
    · change across β p r e.1 ≤ β
      unfold across
      split
      · exact le_rfl
      · exact hβ
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_sum_type]
  have h2 : ∑ e : Fin (h + 1) × E, (d (source u h (.inl e)) + d (sink v h (.inl e))) ≤
      4 * ∑ x, d x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hdeg (fun b => d (l, b)) fun b => hd _
  have h3 : ∑ e : Fin h × B, (d (source u h (.inr e)) + d (sink v h (.inr e))) ≤
      2 * ∑ x, d x := by
    rw [Finset.sum_add_distrib, two_mul, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine add_le_add ?_ ?_
    · rw [Fin.sum_univ_castSucc (fun l : Fin (h + 1) => ∑ b, d (l, b))]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hd _)
    · rw [Fin.sum_univ_succ (fun l : Fin (h + 1) => ∑ b, d (l, b))]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun b _ => hd _)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hβ
  linarith only [h4]

omit [DecidableEq B] [Fintype E] [Fintype B] in
theorem exchange_add {I F : Type} [Fintype F] (a b : F → I) (J K : F → ℝ) (σ : I → Spin N) :
    exchange a b (J + K) σ = exchange a b J σ + exchange a b K σ := by
  simp only [exchange, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The alternating sum of the pressures of the four columns is small when one
marked layer carries a strong field. -/
theorem strong_le (hβ : 0 ≤ β) (hdeg : ∀ d : B → ℝ, (∀ b, 0 ≤ d b) →
    ∑ e, (d (u e) + d (v e)) ≤ 4 * ∑ b, d b) (i : Fin N) (hh : m + n ≤ h) {l : ℕ}
    (h1 : m ≤ l) (h2 : l ≤ m + n) {f : Fin (h + 1) × B → ℝ} {M : ℝ}
    (hf : ∀ x ∈ layer B h l, f x = M) :
    |LayerBridge.Capacity.ratio (fun W => Real.log (partition (potential (N := N) (source u h) (sink v h)
      (active h β m (m + n) + W) i f 0))) (leftPart h β m n) (rightPart h β m n)| ≤
        4 * (6 * β * Fintype.card B * (Real.exp (2 * (6 * β)) * lock i M)) := by
  let S := layer B h l
  let J := active (B := B) (E := E) h β m (m + n)
  let a := source u h
  let b := sink v h
  let U (W : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ) (σ : Fin (h + 1) × B → Spin N) : ℝ :=
    exchange a b W (pin S i σ)
  have hc (W : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ) : Continuous (U W) :=
    (continuous_exchange a b W N).comp (continuous_pin S i)
  have hcard : (S.card : ℝ) = Fintype.card B := by rw [card_layer (h2.trans hh)]
  have hpin (W : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ) :
      pinned a b (J + W) S i f 0 = pinned a b J S i f (U W) := by
    funext σ
    simp only [pinned, exchange_add, Pi.zero_apply, add_zero, U]
  have hU0 : U 0 = 0 := by
    funext σ
    simp [U, exchange]
  have hU2 (W W' : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ) : U (W + W') = U W + U W' :=
    funext fun σ => exchange_add a b W W' _
  have hbound (p r : ℕ) (W : (Fin (h + 1) × E) ⊕ (Fin h × B) → ℝ) (hW : J + W = active h β p r) :
      |Real.log (partition (potential (N := N) a b (J + W) i f 0)) -
        Real.log (partition (pinned (N := N) a b J S i f (U W)))| ≤
          6 * β * Fintype.card B * (Real.exp (2 * (6 * β)) * lock i M) := by
    rw [← hpin, hW, ← hcard]
    exact (bounded_active hβ hdeg h p r).pin_bound (active_nonneg hβ)
      (mul_nonneg (by norm_num) hβ) i continuous_const (fun _ _ _ => rfl) hf
  have hX : J + leftPart h β m n = active h β 0 (m + n) := add_sub_cancel _ _
  have hY : J + rightPart h β m n = active h β m h := add_sub_cancel _ _
  have hin : Inside (before B h l) (U (leftPart h β m n)) := by
    intro σ τ hs
    have hv (x : Fin (h + 1) × B) (hx : (x.1 : ℕ) ≤ l) : pin S i σ x = pin S i τ x := by
      unfold pin
      by_cases hxs : x ∈ S
      · rw [ite_eq_left hxs, ite_eq_left hxs]
      · rw [ite_eq_right hxs, ite_eq_right hxs]
        exact hs x (mem_before.mpr (lt_of_le_of_ne hx fun he => hxs (mem_layer.mpr he)))
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases e with e | e
    · by_cases he : (e.1 : ℕ) < m
      · rw [hv (a (.inl e)) (by change (e.1 : ℕ) ≤ l; omega),
          hv (b (.inl e)) (by change (e.1 : ℕ) ≤ l; omega)]
      · have h0 : leftPart (B := B) (E := E) h β m n (.inl e) = 0 := by
          simp [leftPart, active, within, show m ≤ (e.1 : ℕ) by omega]
        rw [h0, zero_mul, zero_mul]
    · by_cases he : (e.1 : ℕ) < m
      · rw [hv (a (.inr e)) (by change (e.1 : ℕ) ≤ l; omega),
          hv (b (.inr e)) (by change (e.1 : ℕ) + 1 ≤ l; omega)]
      · have h0 : leftPart (B := B) (E := E) h β m n (.inr e) = 0 := by
          simp [leftPart, active, across, show m ≤ (e.1 : ℕ) by omega]
        rw [h0, zero_mul, zero_mul]
  have hout : Outside (before B h l) (U (rightPart h β m n)) := by
    intro σ τ hs
    have hv (x : Fin (h + 1) × B) (hx : l ≤ (x.1 : ℕ)) : pin S i σ x = pin S i τ x := by
      unfold pin
      rw [hs x fun hb => absurd (mem_before.mp hb) (by omega)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases e with e | e
    · by_cases he : m + n < (e.1 : ℕ)
      · rw [hv (a (.inl e)) (by change l ≤ (e.1 : ℕ); omega),
          hv (b (.inl e)) (by change l ≤ (e.1 : ℕ); omega)]
      · have h0 : rightPart (B := B) (E := E) h β m n (.inl e) = 0 := by
          have := e.1.isLt
          simp [rightPart, active, within, show (e.1 : ℕ) ≤ m + n by omega,
            show (e.1 : ℕ) ≤ h by omega]
        rw [h0, zero_mul, zero_mul]
    · by_cases he : m + n ≤ (e.1 : ℕ)
      · rw [hv (a (.inr e)) (by change l ≤ (e.1 : ℕ); omega),
          hv (b (.inr e)) (by change l ≤ (e.1 : ℕ) + 1; omega)]
      · have h0 : rightPart (B := B) (E := E) h β m n (.inr e) = 0 := by
          have := e.1.isLt
          simp [rightPart, active, across, show (e.1 : ℕ) < m + n by omega]
        rw [h0, zero_mul, zero_mul]
  have hz := (cuts_layer u v h l).pinned_ratio J i f (hc (leftPart h β m n))
    (hc (rightPart h β m n)) hin hout
  have hfin := ratio_sub_le (P := fun W => Real.log (partition (potential (N := N) a b (J + W) i f 0)))
    (Q := fun W => Real.log (partition (pinned (N := N) a b J S i f (U W))))
    (X := leftPart h β m n) (Y := rightPart h β m n)
    (hbound m (m + n) 0 (add_zero _)) (hbound 0 h _ (active_split h β m n))
    (hbound 0 (m + n) _ hX) (hbound m h _ hY)
  have hq : LayerBridge.Capacity.ratio (fun W => Real.log (partition (pinned (N := N) a b J S i f (U W))))
      (leftPart h β m n) (rightPart h β m n) = 0 := by
    rw [← hz]
    simp only [LayerBridge.Capacity.ratio, hU0, hU2]
    rfl
  rw [hq, sub_zero] at hfin
  exact hfin

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
