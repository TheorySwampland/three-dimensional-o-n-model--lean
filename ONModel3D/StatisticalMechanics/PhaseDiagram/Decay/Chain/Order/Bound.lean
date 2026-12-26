module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Square

/-! Upper bounds for arbitrary optional subsets. A single scale common to
the ordinary moment and the second coefficients survives the ratio inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {D : Finset (Fin n)} {f : Fin n → Fin N → ℝ} {c C M : ℝ}

def allowance (c C : ℝ) (n : ℕ) : ℝ := C * (max 1 (2 ^ n * C / c)) ^ n

theorem allowance_pos (c : ℝ) (hC : 0 < C) (n : ℕ) : 0 < allowance c C n := by
  unfold allowance
  positivity

theorem Context.optional_bound (H : Context i j β ν)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1) (x : Fin n → Site)
    (hn : Even n) (hD : Even D.card) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (h1 : c * M ≤ Circle.word i j ν R f x Finset.univ ∅)
    (h2 : Circle.word i j ν R f x Finset.univ ∅ ≤ C * M)
    {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k)
    (h3 : ∀ S ∈ D.powersetCard 2,
      (∏ k ∈ S, w k) * Circle.word i j ν R f x Finset.univ S ≤ C * M) :
    (∏ k ∈ D, w k) * Circle.word i j ν R f x Finset.univ D ≤ allowance c C n * M := by
  have h := optional_cap H.state H.ne hn hf hD (mul_pos hc hM) (mul_pos hC hM) h1 h2 hw h3
  rw [← mul_assoc (2 ^ n : ℝ),mul_div_mul_right _ _ hM.ne'] at h
  rwa [allowance,mul_right_comm C _ M]

/-- When the original number of labels is odd, use the square at `o` with
weight equal to the tensor unit. -/
theorem Context.auxiliary_bound (H : Context i j β ν)
    {o k : Fin n} {g : Fin N → ℝ} (hko : k ≠ o) (h0 : f o = 0)
    (hf : ∀ l, l ≠ o → ∑ a ∈ Finset.univ.erase i, f l a ^ 2 = 1)
    (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) (hcf : ∀ l, 1 ≤ skew i g (f l))
    (x : Fin n → Site) (hn : Even n) (ho : o ∉ D) (hk : k ∉ D) (hD : Odd D.card)
    (hd : double i j ν R ≤ 1) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (h1 : c * M ≤ Circle.word i j ν R f x Finset.univ ∅)
    (h2 : ∀ (v : Fin n → Fin N → ℝ), (v = f ∨ v = Function.update f o g) →
      ∀ (s S : Finset (Fin n)), Admissible i v S → S ⊆ s →
      S.card ≤ 2 → k ∈ s \ S → Circle.word i j ν R v x s S ≤ C * M) :
    Circle.word i j ν R f x (Circle.others o) D ≤ N * (allowance c (2*C) n * M) := by
  have hu (l) : ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1 := by
    by_cases hl : l = o
    · simp [hl,h0]
    · exact (hf l hl).le
  have hu' (l) : ∑ a ∈ Finset.univ.erase i, Function.update f o g l a ^ 2 = 1 := by
    by_cases hl : l = o
    · rwa [hl,Function.update_self]
    · rw [Function.update_of_ne hl]
      exact hf l hl
  have hev : Even (insert o D).card := by
    rw [Finset.card_insert_of_notMem ho]
    exact hD.add_one
  have h3 := Growth.double_pos H.state H.ne R
  let w (l) := if l = o then double i j ν R else 1
  have hw (l) : 0 ≤ w l := by unfold w; split_ifs <;> positivity
  have h4 := h2 f (.inl rfl) Finset.univ ∅ ⟨hu,by simp⟩ (Finset.empty_subset _) (by simp) (by simp)
  refine (word_drop H.state H.ne hu h0 ho x).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← product_one (double i j ν R) (o := o) (D := insert o D) (Finset.mem_insert_self _ _)]
  refine H.optional_bound hu x hn hev hc (by positivity) hM h1
    (h4.trans (by linarith [mul_pos hC hM])) hw (fun S hS => ?_)
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hS
  have hkS : k ∉ S := fun h => (Finset.mem_insert.mp (hsub h)).elim hko hk
  by_cases hos : o ∈ S
  · have he : (S.erase o).card = 1 := by rw [Finset.card_erase_of_mem hos,hcard]
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp he
    have hvo : v ≠ o := Finset.ne_of_mem_erase (by rw [hv]; simp : v ∈ S.erase o)
    have he : S = {o,v} := by rw [← hv,Finset.insert_erase hos]
    subst S
    have hkv : k ≠ v := fun e => hkS (by simp [e])
    rw [show (∏ l ∈ ({o,v} : Finset (Fin n)), w l) = double i j ν R from product_one _ hos]
    refine (word_square H.state H.ne hu h0 hg hcf x hvo).trans ?_
    have h5 := h2 f (.inl rfl) (Circle.others o) {v} ⟨hu,fun l hl => hf l (by rwa [Finset.mem_singleton.mp hl])⟩
      (by simp [Circle.others,hvo]) (by simp) (by simp [Circle.others,hko,hkv])
    have h6 := h2 (Function.update f o g) (.inr rfl) Finset.univ {o,v} ⟨fun l => (hu' l).le,fun l _ => hu' l⟩
      (Finset.subset_univ _) hcard.le (by simp [hkS])
    have h7 := (mul_le_mul_of_nonneg_left h6 h3.le).trans (mul_le_of_le_one_left (by positivity) hd)
    linarith
  · rw [show (∏ l ∈ S, w l) = 1 from product_skip _ hos,one_mul]
    have h5 := h2 f (.inl rfl) Finset.univ S ⟨hu,fun l hl => hf l (fun e => hos (e ▸ hl))⟩
      (Finset.subset_univ _) hcard.le (by simp [hkS])
    linarith [mul_pos hC hM]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
