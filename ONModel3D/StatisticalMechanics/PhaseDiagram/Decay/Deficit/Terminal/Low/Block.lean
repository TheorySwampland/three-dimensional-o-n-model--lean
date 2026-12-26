module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Budget
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Mark

/-! Uniform cost for the zero-field blocks of the low Appell Gram matrix. The
entire marked width factor may be assigned to just one copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r : ℕ} {A s w K u : ℝ} {p t : ℤ} {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Finset Site}

theorem quarter_le_sqrt_cost (hu : 0 < u) (hu' : u ≤ 1) :
    Real.sqrt u ≤ u^(1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)

theorem fixed_cross (h : Setting β ν i j) (hh : Region s w A R r p)
    (hz : Prior i j ν A K R r) (h₂ : 2 ≤ Fintype.card J) (h₆ : Fintype.card J ≤ 6)
    (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (d : J → Prop) [DecidablePred d] (hd : ∃ a, d a) (hd' : ∃ a, ¬d a)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (a : J) (hi : ∀ x ∈ X a, x 0 ∈ levels t u R) :
    Cross 4 (bend d (clip (slab s w R) X (baseJet i j ν R)))
      (((r:ℝ)^(2*K))^Fintype.card J * u^(1/4:ℝ)) := by
  have hk : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast h₂
  have hν := (Growth.reflected h.state).1
  have hR : 2 ≤ R := (by norm_num : 2 ≤ 16).trans hh.radius
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have hK := hz.positive
  intro _
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  by_cases hj : Fintype.card J ≤ 3
  · refine (hz.thin hν hR hh.width hu₀.le h₂ hj d hd hd' a hi).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hr : (216:ℝ) ≤ r := by exact_mod_cast hh.large
    refine le_trans (b := (r:ℝ)^(2:ℝ)) ?_ (Real.rpow_le_rpow_of_exponent_le hh.order'
      (by nlinarith))
    rw [Real.rpow_two]; nlinarith
  · have h₄ : 4 ≤ Fintype.card J := by omega
    have h₆' : Fintype.card J ≤ 2*r := by have := hh.large; omega
    have hf : Fits (slab s w R) A R r p X univ :=
      ⟨hX,fun a ha => absurd (mem_univ a) ha⟩
    have h₁ := hz.band hh hν h₄ h₆' hf hu₀.le a hi
    rw [card_univ] at h₁
    have h₀ := (isCross (by norm_num : (2:ℝ) ≤ 4)).bending d
      (clip (slab s w R) X (baseJet i j ν R))
    refine h₀.trans ?_
    rw [clip_size (fun a => (hX a).trans (filter_subset _ _))]
    exact h₁.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hh.order' (by nlinarith))
      (quarter_le_sqrt_cost hu₀ hu') (Real.sqrt_nonneg _) (by positivity))

theorem fixed_block (h : Setting β ν i j) (hh : Region s w A R r p)
    (hz : Prior i j ν A K R r) (h₆ : Fintype.card J ≤ 6)
    (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (d : J → Bool) (hu : 1/R ≤ u) (hu' : u ≤ 1) (e : J) (hi : ∀ x ∈ X e, x 0 ∈ levels t u R)
    (B : Finset J) (hb : ¬ Table.Partition.Within d B) :
    Cross 4 (bend (fun a : ↥B => d a.val = true)
      (clip (slab s w R) (fun a : ↥B => X a.val) (baseJet i j ν R)))
      (∏ a ∈ B, marked e (u^(1/4:ℝ)) (fun _ => 6*(r:ℝ)^(2*K)) a / 6) := by
  obtain ⟨h₂,hd,hd'⟩ := crossing hb
  have h₂' : 2 ≤ Fintype.card ↥B := by simpa using h₂
  have h₆' : Fintype.card ↥B ≤ 6 := by simpa using (card_le_univ B).trans h₆
  have hc (a : ↥B) := hX a.val
  intro _
  rw [marked_div,prod_const,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0),
    ← Fintype.card_coe B]
  by_cases hm : e ∈ B
  · rw [ite_eq_left hm]
    exact fixed_cross h hh hz h₂' h₆' hc _ hd hd' hu hu' ⟨e,hm⟩ hi
  · rw [ite_eq_right hm]
    obtain ⟨a,ha⟩ := hd
    have h₁ := fixed_cross h hh hz h₂' h₆' hc _ ⟨a,ha⟩ hd' (hu.trans hu') le_rfl a
      (fun _ hx => all_levels (mem_filter.mp (hc _ hx)).1)
    rw [Real.one_rpow] at h₁
    exact h₁


variable {E : (SpinConfiguration N → ℝ) → ℝ} {C g : ℝ}

theorem LowBound.rest (h : LowBound i j ν R (ahead (slab s w R) A R r p) E C)
    (h₁ : E (fun _ => 1) = 1) (hC : 1 ≤ C) (hg : 1 ≤ g)
    (h₆ : Fintype.card J ≤ 6) (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (e : J) (hi : ∀ x ∈ X e, x 0 ∈ levels t u R)
    (B : Finset J) :
    rect (fun a : ↥B => X a.val) (fun x => E (removed (fun _ => True)
      (state ν.toMeasure) (signalAt i j ν R) x)) ≤
      C * ∏ a ∈ B, marked e (u^(1/4:ℝ)) (fun _ => g) a := by
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  rw [marked_const,mul_comm (g^#B)]
  have h₆' : Fintype.card ↥B ≤ 6 := by simpa using (card_le_univ B).trans h₆
  let Y := fun a : ↥B => X a.val
  have hY (a : ↥B) : Y a ⊆ ahead (slab s w R) A R r p := hX _
  rw [← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right (a := C * if e ∈ B then u^(1/4:ℝ) else 1)
    (by split <;> positivity) (one_le_pow₀ hg))
  by_cases hb : e ∈ B
  · rw [ite_eq_left hb]
    simp_rw [← appell_eq]
    exact h _ h₆' Y hY _ _ hu hu' ⟨e,hb⟩ hi
  · rw [ite_eq_right hb]
    rcases B.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · let : IsEmpty ↥(∅ : Finset J) := ⟨fun i => notMem_empty _ i.property⟩
      rw [rect_size]
      simpa [size,removed_empty,h₁] using hC
    · simp_rw [← appell_eq]
      have h₂ := h _ h₆' Y hY 0 1 (hu.trans hu') le_rfl ⟨a,ha⟩
        (fun _ hx => all_levels (mem_filter.mp (hX a hx)).1)
      rw [Real.one_rpow] at h₂
      exact h₂


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
