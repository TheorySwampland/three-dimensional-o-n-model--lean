module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Branch

/-! Iteration of slow/fine.md (7). Every layer uses the unshifted state for
counting branches and a decreasing set of remaining differences for the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice

open MeasureTheory Finset Cumulant

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]

/-- The geometric conditions on all reachable states. A pending slot cannot
participate in a close pair and must be free when its difference is joined. -/
structure Run (W : Choice ι Ω μ) (s₀ : State ι) (H : ℕ → Finset ι) (A : ℕ → ℝ) (a : ι → ℝ) : Prop where
  good : ∀ U, (W.view U).Good
  end_empty : H W.base.last = ∅
  fewer : ∀ t < W.base.last, H (t+1) ⊆ H t
  nonneg : ∀ t ≤ W.base.last, 0 ≤ A t
  amount : ∀ t < W.base.last, A (t+1) = (∏ i ∈ H t \ H (t+1), a i) * A t
  join : ∀ t < W.base.last, ∀ i ∈ H t \ H (t+1), W.CanJoin (t+1) i (a i)
  close : ∀ t s, Reach W.base.frame 0 W.base.last s₀ t s → t < W.base.last →
    ∀ C f g, Close W.base.frame (t+1) s C f g → W.Pair (H t) (t+1) s C f g
  free : ∀ t s, Reach W.base.frame 0 W.base.last s₀ t s → t < W.base.last →
    ∀ i, State.Free W.base.frame (t+1) s i → W.Free (H t) (t+1) s i
  open_slot : ∀ t s, Reach W.base.frame 0 W.base.last s₀ t s → t < W.base.last →
    ∀ i ∈ H t \ H (t+1), State.Free W.base.frame (t+1) s i

variable [Fintype ι] [IsProbabilityMeasure μ] {W : Choice ι Ω μ} {s₀ : State ι}
  {H : ℕ → Finset ι} {A : ℕ → ℝ} {a : ι → ℝ} {t : ℕ} {E X : ℝ}

theorem Run.advance_test (r : W.Run s₀ H A a) {Z : Ω → ℝ} (hZ : W.Probes Z) (ht : t < W.base.last) (he : 0 ≤ E) (hx : 0 ≤ X)
    (herr : ∀ s, Reach W.base.frame 0 W.base.last s₀ t s →
      W.cost (H t) (A t) (t+1) (W.base.weight s) ≤ E)
    (next : ∀ s D, Reach W.base.frame 0 W.base.last s₀ (t+1) s →
      W.Ready (H (t+1)) (A (t+1)) (t+1) 0 0 s D →
        |W.assess Z (H (t+1)) s D| ≤ branch s * X)
    (s : State ι) (D : Dress ι Ω Unit) (hs : Reach W.base.frame 0 W.base.last s₀ t s)
    (V : W.Ready (H t) (A t) t 0 0 s D) :
    |W.assess Z (H t) s D| ≤ branch s * (X + 2 * W.base.label * E) := by
  have ha := r.nonneg t ht.le
  suffices h : ∀ m : ℕ, ∀ s D, Reach W.base.frame 0 W.base.last s₀ t s →
      W.Ready (H t) (A t) (t+1) 2 2 s D → order s ≤ m →
      |W.assess Z (H t) s D| ≤ branch s * (X + (m + W.base.label) * E) by
    have hm : order s ≤ W.base.label :=
      (sum_le_sum fun C _ => Nat.sub_le _ _).trans V.card
    simpa only [two_mul] using h _ _ _ hs (V.next r.good) hm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u D hu V hm
    by_cases hc : ∃ C f g, Close W.base.frame (t+1) u C f g
    · obtain ⟨C,f,g,c⟩ := hc
      have ho := order_last c
      have hm' : 0 < m := by omega
      set Y := X + ((m-1:ℕ) + (W.base.label:ℝ)) * E
      have hy : 0 ≤ Y := by unfold Y; positivity
      have e : X + ((m:ℝ) + W.base.label) * E = Y + E := by
        unfold Y
        rw [Nat.cast_sub hm', Nat.cast_one]
        ring
      rw [e]
      exact V.branch_test r.good hZ ha ht (r.close _ _ hu ht _ _ _ c) c (herr _ hu) hy
        fun u' D' hs' ho' V' => ih (m-1) (by omega) _ _ (.step hu ht hs') V' (by omega)
    push Not at hc
    have hj := r.join t ht
    obtain ⟨D',V',hD⟩ := V.layer_test r.good hZ ha (Nat.succ_pos t) ht (r.free _ _ hu ht) sdiff_subset a hj
      (r.open_slot _ _ hu ht)
    have hsub : H t \ (H t \ H (t+1)) = H (t+1) := by
      ext i
      simp only [mem_sdiff]
      have := @r.fewer t ht i
      tauto
    rw [hsub, ← r.amount t ht] at V'
    rw [hsub] at hD
    have hn := next _ _ (.next hu ht hc) V'
    refine absorb (branch_pos u) (by positivity) (hD.trans ?_) hn
    exact mul_le_mul (by simp) (herr _ hu)
      (cost_nonneg r.good ha (Tower.weight_pos (r.good ∅) u).le) (by positivity)

theorem Run.advance (r : W.Run s₀ H A a) (ht : t < W.base.last) (he : 0 ≤ E) (hx : 0 ≤ X)
    (herr : ∀ s, Reach W.base.frame 0 W.base.last s₀ t s →
      W.cost (H t) (A t) (t+1) (W.base.weight s) ≤ E)
    (next : ∀ s D, Reach W.base.frame 0 W.base.last s₀ (t+1) s →
      W.Ready (H (t+1)) (A (t+1)) (t+1) 0 0 s D →
        |W.total (H (t+1)) s D| ≤ branch s * X)
    (s : State ι) (D : Dress ι Ω Unit) (hs : Reach W.base.frame 0 W.base.last s₀ t s)
    (V : W.Ready (H t) (A t) t 0 0 s D) :
    |W.total (H t) s D| ≤ branch s * (X + 2 * W.base.label * E) :=
  r.advance_test (own r.good) ht he hx herr next s D hs V

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Choice
end
