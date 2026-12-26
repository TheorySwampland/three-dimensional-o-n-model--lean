module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Uniform
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Auxiliary

/-! Extending a route across additional, unchanged interactions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram

variable {V E J : Type} (χ : E → XY.Charge V) (ξ : J → XY.Charge V)

def extend (l : List (E × Bool)) : List ((E ⊕ J) × Bool) :=
  l.map fun e => (Sum.inl e.1, e.2)

theorem route_extend (l : List (E × Bool)) : route (Sum.elim χ ξ) (extend l) = route χ l := by
  simp [route, extend, Function.comp_def]

variable [Fintype V] [Fintype E] [Fintype J] {A B : E → ℝ} {b : J → ℝ}

theorem transport_extra (hA : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ b j) (hB : ∀ i, A i ≤ B i)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) (p : XY.Charge V) (l : List (E × Bool))
    {m : ℕ} (hm : l.length ≤ m) (hgap : ∀ i ∈ l, A i.1 + x ≤ B i.1) :
    XY.coefficient (Sum.elim χ ξ) (Sum.elim A b) p * (x / (2 * m)) ^ m ≤
      XY.coefficient (Sum.elim χ ξ) (Sum.elim B b) (p * route χ l) := by
  have hu : ∀ i : E ⊕ J, Sum.elim A b i ≤ Sum.elim B b i := by
    rintro (e | j)
    · exact hB e
    · exact le_rfl
  rw [← route_extend χ ξ l]
  refine transport_bounded _ (sum_nonneg hA hb) hu hx hx' p _
    (by simpa [extend] using hm) ?_
  intro i hi
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'
  exact hgap v hv

theorem transport_price (hA : ∀ i, 0 ≤ A i) (hb : ∀ j, 0 ≤ b j) (hB : ∀ i, A i ≤ B i)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 2) (p : XY.Charge V) (l : List (E × Bool))
    {m : ℕ} (hm : l.length ≤ m) (hgap : ∀ i ∈ l, A i.1 + x ≤ B i.1) :
    XY.coefficient (Sum.elim χ ξ) (Sum.elim A b) p ≤
      (2 * (m + 1 : ℝ) / x) ^ m *
        XY.coefficient (Sum.elim χ ξ) (Sum.elim B b) (p * route χ l) := by
  have h := transport_extra χ ξ hA hb hB hx.le hx' p l hm hgap
  by_cases he : m = 0
  · simpa [he] using h
  have hc := XY.coefficient_nonneg (Sum.elim χ ξ) (sum_nonneg hA hb) p
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (2 * (m + 1 : ℝ) / x) ^ m),
    div_eq_mul_inv]
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ x / (2 * (m + 1 : ℝ)))
    (div_le_div_of_nonneg_left hx.le (by positivity : 0 < 2 * (m : ℝ))
      (by linarith only)) m
  rw [← inv_pow, inv_div]
  exact (mul_le_mul_of_nonneg_left hq hc).trans h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
