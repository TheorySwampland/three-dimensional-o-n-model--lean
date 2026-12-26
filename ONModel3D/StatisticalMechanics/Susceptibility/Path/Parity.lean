module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Component

/-! The untouched spin coordinates and the orthogonal field are unaffected
by sign changes. Only even multiplicities at each slot can survive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large.Sign (flip_hidden flip_other integral_flip)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

/-- A moment before inserting the three families of graph letters. -/
def initial (p : Degree V) : ℝ :=
  ∫ σ, monomial A p σ * Real.exp (exterior A σ) ∂prior V N

def reflect (s : Slot V) : (V → Spin N) → V → Spin N :=
  FixedCenter.Large.Sign.flip (color A s.1) (fun x => if x = s.2 then -1 else 1)

theorem exterior_reflect (s : Slot V) (σ : V → Spin N) :
    exterior A (reflect A s σ) = exterior A σ := by
  apply exterior_congr
  intro x c hi hj hk
  apply flip_other
  rcases s with ⟨d,y⟩
  fin_cases d <;> simp [color, hi, hj, hk]

omit [Fintype V] in
theorem reflect_coord (s t : Slot V) (σ : V → Spin N) :
    (reflect A s σ t.2).val (color A t.1) =
      (if t = s then -1 else 1) * (σ t.2).val (color A t.1) := by
  rcases s with ⟨a,x⟩
  rcases t with ⟨b,y⟩
  by_cases hc : b = a
  · subst b
    by_cases he : y = x <;> simp [reflect, he, FixedCenter.Large.Sign.unit]
  · have hn := (color_injective A).ne hc
    simp [reflect, hc, flip_other _ _ _ hn]

theorem initial_odd (p : Degree V) (s : Slot V) (hs : Odd (p s)) : initial A p = 0 := by
  have hm (σ : V → Spin N) : monomial A p (reflect A s σ) = -monomial A p σ := by
    have hu : (∏ t : Slot V, (if t = s then (-1 : ℝ) else 1) ^ p t) = -1 := by
      rw [Finset.prod_eq_single s (fun t _ ht => by simp [ht]) (fun h => False.elim (h
        (Finset.mem_univ s)))]
      simp [hs.neg_one_pow]
    simp only [monomial, reflect_coord, mul_pow, Finset.prod_mul_distrib, hu, neg_one_mul]
  have h : (∫ σ, monomial A p (reflect A s σ) * Real.exp (exterior A (reflect A s σ)) ∂prior V N) =
      initial A p := integral_flip (a := color A s.1) _ (fun σ =>
        monomial A p σ * Real.exp (exterior A σ))
  simp only [exterior_reflect, hm, neg_mul, integral_neg, initial] at h
  exact neg_eq_self.mp h

omit [Fintype V] [DecidableEq V] in
theorem even_or_odd (p : Degree V) :
    (∃ q, p = q + q) ∨ ∃ s, Odd (p s) := by
  by_cases h : ∀ s, Even (p s)
  · choose q hq using h
    exact .inl ⟨q, funext hq⟩
  · obtain ⟨s,hs⟩ := not_forall.mp h
    exact .inr ⟨s, Nat.not_even_iff_odd.mp hs⟩

theorem initial_nonneg (p : Degree V) : 0 ≤ initial A p := by
  rcases even_or_odd p with ⟨q,rfl⟩ | ⟨s,hs⟩
  · refine integral_nonneg fun σ => mul_nonneg ?_ (Real.exp_pos _).le
    rw [monomial_add]
    exact mul_self_nonneg _
  · rw [initial_odd A p s hs]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
